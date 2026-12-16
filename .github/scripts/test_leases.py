from datetime import datetime, timedelta, timezone
import json
import unittest
from unittest.mock import patch

import claims
import leases


NOW = datetime(2026, 11, 30, tzinfo=timezone.utc)
TASK = ("proof", "sample.size")
MARK = claims.confirmation(TASK)


def pull(number, key="sample.size", tags=(), days=0, draft=True):
    return dict(number=number, base={"ref": "main"}, state="open", draft=draft,
                user={"login": "claimant", "type": "User"},
                created_at=(NOW - timedelta(days=days)).isoformat(),
                labels=[{"name": tag} for tag in tags],
                body=f"Target: sample\nContribution: proof\nObligation: {key}")


class LeaseTests(unittest.TestCase):
    def setUp(self):
        self.api = patch.object(leases, "api", return_value="[]").start()
        patch.object(leases.subprocess, "run").start()
        self.addCleanup(patch.stopall)

    def run_claims(self, *pulls):
        leases.reconcile("org/repo", pulls, {TASK, ("proof", "sample.other")}, NOW)

    def test_pending_replay_then_confirmation(self):
        draft = dict(pull(7), created_at=datetime.now(timezone.utc).isoformat())
        plan = {"targets": [{"milestones": [dict(id=TASK[1], scope="registered", requires=[])]}]}
        with patch.object(leases, "hosted", side_effect=[(None, []), (set(), [draft])]), \
                patch.object(leases, "read_plan", return_value=plan):
            leases.sync("org/repo")
            self.api.assert_not_called()
            leases.sync("org/repo")
            self.assertEqual(claims.labels(draft), {MARK})

    def test_simultaneous_claims_and_independent_sibling(self):
        for order in [(1, 2), (2, 1)]:
            first, second = pull(order[0]), pull(order[1])
            sibling = pull(3, "sample.other")
            self.run_claims(first, second, sibling)
            by_number = {p["number"]: p for p in (first, second)}
            self.assertEqual(claims.labels(by_number[1]), {MARK})
            self.assertEqual(claims.labels(by_number[2]), {claims.CONFLICT})
            self.assertEqual(claims.labels(sibling), {"claim:proof:sample.other"})
            self.run_claims(by_number[2])
            self.assertFalse(claims.owners([by_number[2]]))

    def test_invalid_or_blocked_tasks_never_confirm(self):
        for body in ["Target: sample\nContribution: scope", "Target: repository\nContribution: maintenance",
                     pull(1)["body"] + "\nObligation: sample.size", pull(1, "other.size")["body"],
                     pull(1, "sample.blocked")["body"]]:
            p = dict(pull(1), body=body)
            self.run_claims(p)
            self.assertFalse(claims.labels(p))
        self.api.assert_not_called()

    def test_expiry_boundary_and_activity(self):
        self.assertEqual(leases.LEASE, timedelta(hours=48))
        cutoff = NOW - leases.LEASE
        p = pull(1, days=2)
        self.assertTrue(leases.idle("org/repo", p, cutoff))
        self.assertFalse(leases.idle("org/repo", pull(2, days=1), cutoff))
        self.assertFalse(leases.idle("org/repo", pull(3, days=4, draft=False), cutoff))
        # Only the claimant's own comment renews. Another person or a bot does not.
        for login, kind in (("claimant", "User"), ("someone", "User"), ("ci[bot]", "Bot")):
            comment = dict(user=dict(login=login, type=kind), created_at=NOW.isoformat())
            self.api.side_effect = [json.dumps([[comment]]), "[]"]
            self.assertEqual(leases.idle("org/repo", p, cutoff), login != "claimant")

    def test_only_recent_github_author_pushes_renew(self):
        cutoff = NOW - leases.LEASE
        run = dict(actor=dict(login="claimant"), display_title="Claim leases synchronize #1",
                   created_at=NOW.isoformat())
        for change, idle in [({}, False), ({"actor": {"login": "other"}}, True),
                             ({"display_title": "Claim leases synchronize #2"}, True),
                             ({"display_title": "Claim leases edited #1"}, True),
                             ({"created_at": cutoff.isoformat()}, True),
                             ({"created_at": (NOW + timedelta(days=1)).isoformat()}, True)]:
            with self.subTest(change=change):
                pages = [dict(total_count=1, workflow_runs=[]), dict(total_count=1, workflow_runs=[run | change])]
                self.api.side_effect = ["[]", json.dumps(pages)]
                self.assertEqual(leases.idle("org/repo", pull(1, days=3), cutoff), idle)
                self.assertIn("runs?event=pull_request_target&actor=claimant", self.api.call_args.args[1])

    def test_incomplete_activity_cannot_expire_a_draft(self):
        self.api.side_effect = ["[]", json.dumps([dict(total_count=1001, workflow_runs=[])])]
        with self.assertRaisesRegex(RuntimeError, "Incomplete GitHub activity"):
            leases.idle("org/repo", pull(1, days=3), NOW - leases.LEASE)

    def test_idle_draft_released_and_late_activity_cannot_displace_successor(self):
        old = pull(1, tags=[MARK], days=3)
        self.api.side_effect = lambda repo, path, *args: json.dumps(old) if path == "pulls/1" else "[]"
        self.run_claims(old)
        self.assertEqual(claims.labels(old), {claims.EXPIRED})
        new = pull(2)
        old["created_at"] = NOW.isoformat()
        self.run_claims(old, new)
        self.assertIn(claims.CONFLICT, claims.labels(old))
        self.assertEqual(claims.labels(new), {MARK})
        self.run_claims(pull(1, tags=[MARK]), new)
        self.assertEqual(claims.labels(new), {MARK})

    def test_reopened_claim_cannot_displace_lower_numbered_successor(self):
        closed = dict(pull(10, tags=[MARK]), state="closed", pull_request={"merged_at": None})
        merged = dict(pull(9, tags=[MARK]), state="closed", pull_request={"merged_at": NOW.isoformat()})

        def github(repo, path, *args):
            if path.startswith("issues?"):
                self.assertIn("state=closed", path)
                self.assertIn("labels=claim%3Aproof%3Asample.size", path)
                return json.dumps([[merged], [closed]])
            if path == "issues/10/labels/claim%3Aproof%3Asample.size":
                self.assertEqual(args, ("-X", "DELETE"))
                closed["labels"] = []
            return "[]"

        self.api.side_effect = github
        successor = pull(5)
        self.run_claims(successor)
        self.assertEqual(claims.labels(successor), {MARK})
        self.assertEqual(claims.labels(merged), {MARK})
        closed["state"] = "open"
        self.run_claims(closed, successor)
        self.assertEqual(claims.labels(successor), {MARK})
        self.assertEqual(claims.labels(closed), {claims.CONFLICT})

    def test_renew_if_free_and_recheck_activity_during_label_write(self):
        old = pull(1, tags=[claims.EXPIRED])
        self.run_claims(old)
        self.assertEqual(claims.labels(old), {MARK})
        self.api.reset_mock()
        self.api.return_value = json.dumps(old)
        with patch.object(leases, "idle", side_effect=[True, False]):
            self.run_claims(old)
        self.assertEqual(claims.labels(old), {MARK})
        self.assertFalse(any("comments" in call.args[1] for call in self.api.call_args_list))

    def test_confirmation_waits_and_submit_fails_closed(self):
        with patch.object(claims, "open_pulls", side_effect=[[pull(1)], [pull(1, tags=[MARK])]]), \
                patch.object(claims.time, "sleep") as sleep:
            claims.require_owner("repo", 1, TASK, attempts=2)
            sleep.assert_called_once()
        for pulls in [[], [pull(1)], [pull(1, tags=[claims.EXPIRED])], [pull(1, tags=[claims.CONFLICT])],
                      [pull(1), pull(2, tags=[MARK])], [pull(1, "sample.other", [MARK])]]:
            with patch.object(claims, "open_pulls", return_value=pulls), self.assertRaises(SystemExit):
                claims.require_owner("repo", 1, TASK)
