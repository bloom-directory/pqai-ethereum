from pathlib import Path
from sample_tree import plan, write_tree
from contextlib import redirect_stdout
from io import StringIO
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch
import json
import board


class LocalClaimTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name)
        source = Path(__file__).resolve().parents[2]
        write_tree(self.repo)
        shutil.copytree(source / ".github/scripts", self.repo / ".github/scripts")
        shutil.copy(source / "ltp", self.repo)
        self.call("git", "init", "-b", "main")
        self.call("git", "add", ".")
        self.call("git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                  "commit", "--no-gpg-sign", "-m", "Base")

    def call(self, *args, ok=True):
        result = subprocess.run(args, cwd=self.repo, capture_output=True, text=True)
        self.assertEqual(result.returncode == 0, ok, result.stderr)
        return result.stdout

    def test_local_lease(self):
        self.assertIn("sample.size", self.call("./ltp", "next"))
        self.assertIn("Obligation: sample.size", self.call("./ltp", "claim", "sample.size", "--dry-run"))
        self.assertEqual(self.call("git", "branch", "--show-current").strip(), "main")
        self.call("./ltp", "claim", "sample.unknown", ok=False)
        self.call("./ltp", "claim", "sample.size", "--scope", "--dry-run", ok=False)
        self.call("./ltp", "claim", "sample.size")
        self.assertEqual(self.call("git", "branch", "--show-current").strip(), "claim/sample.size")
        self.call("./ltp", "claim", "sample.size", ok=False)
        self.call("./ltp", "claim", "sample", ok=False)
        self.call("./ltp", "submit", ok=False)
        self.assertEqual(self.call("git", "remote"), "")

    def test_planned_scopes_are_separate_from_proofs(self):
        self.assertNotIn("other.read", self.call("./ltp", "next"))
        scopes = self.call("./ltp", "next", "--scope")
        self.assertIn("other.read", scopes)
        self.assertNotIn("verifier.execution", scopes)
        self.call("./ltp", "claim", "other.read", ok=False)
        self.call("./ltp", "claim", "verifier.execution", "--scope", ok=False)
        self.call("./ltp", "claim", "verifier", "--scope", ok=False)
        self.call("./ltp", "claim", "other.read", "--scope")
        self.assertNotIn("other.read", self.call("./ltp", "next", "--scope"))
        self.call("./ltp", "claim", "other.read", "--scope", ok=False)
        self.call("git", "switch", "main")
        self.call("./ltp", "claim", "sample.header", "--scope")
        self.call("./ltp", "next", "--scope", ok=False)


class HostedBoardTests(unittest.TestCase):
    def hosted(self, checks, head="main-sha", dirty=""):
        responses = ["main-sha", head, dirty, json.dumps({"check_runs": checks}), "[[]]"]
        with patch.object(board, "output", side_effect=responses):
            return board.hosted("owner/repo")

    def test_obsolete_scope_lease_does_not_reserve_a_proof(self):
        targets = {"sample": {"milestones": [{"id": "sample.size", "requires": []}]}}
        pull = dict(number=1, state="open", user=dict(login="user"),
                    body="Target: sample\nContribution: scope\nObligation: sample.size")
        with patch.object(board, "read_plan", plan), redirect_stdout(StringIO()) as out:
            board.board(targets, set(), [pull])
        self.assertIn("sample - sample.size ", out.getvalue())

    def test_require_current_checkout_and_successful_replay(self):
        good = dict(app=dict(slug="github-actions"), conclusion="success",
                    output=dict(summary=json.dumps(dict(revision="main-sha", proved=[]))))
        self.assertEqual(self.hosted([good]), (set(), []))
        with self.assertRaises(SystemExit):
            self.hosted([good], head="stale")
        with self.assertRaises(SystemExit):
            self.hosted([good], dirty=" M catalogue.json")
        for checks in [[], [dict(good, conclusion="failure")], [dict(good, app=None)],
                       [dict(good, output=dict(summary='{"revision":"old","proved":[]}'))]]:
            with self.subTest(checks=checks), self.assertRaises(SystemExit):
                self.hosted(checks)
