from pathlib import Path
from sample_tree import plan, write_tree
from contextlib import redirect_stdout
from io import StringIO
import os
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


    def test_target_wide_claims_rejected_even_when_available(self):
        self.call("./ltp", "claim", "sample", ok=False)
        self.call("./ltp", "claim", "other", "--scope", ok=False)
        self.call("git", "branch", "claim/sample")
        self.assertIn("sample.size", self.call("./ltp", "next"))

    def hosted_setup(self, owner):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        base = Path(tmp.name)
        remote = base / "remote.git"
        self.call("git", "clone", "--bare", ".", str(remote))
        self.call("git", "config", "user.name", "Test")
        self.call("git", "config", "user.email", "test@example.invalid")
        self.call("git", "config", "commit.gpgsign", "false")
        self.call("git", "remote", "add", "origin", f"git@github.com:{owner}/pqai-ethereum.git")
        if owner != "bloom-directory":
            self.call("git", "remote", "add", "upstream", "https://github.com/bloom-directory/pqai-ethereum")
        # Exercise a real branch, empty commit, fetch and push without network access.
        git = base / "git"
        git.write_text("""#!/bin/sh
case "$3" in
    fetch) exec "$REAL_GIT" fetch "$REMOTE" "main:refs/remotes/$UP/main" ;;
    push) shift 6; exec "$REAL_GIT" push "$REMOTE" "$@" ;;
esac
exec "$REAL_GIT" "$@"
""")
        git.chmod(0o755)
        gh = base / "gh"
        gh.write_text(r"""#!/usr/bin/env python3
import json, os, sys, subprocess
from pathlib import Path
remote = Path(os.environ["REMOTE"])
args = sys.argv[1:]
cmd = " ".join(args[:2])
if cmd == "api user":
    print("alice")
elif cmd.startswith("api users/"):
    print("User" if args[1] == "users/alice" else "Organization")
elif cmd.endswith("commits/main"):
    subprocess.run(["git", "rev-parse", "main"], check=True)
elif cmd.endswith("check-runs"):
    revision = subprocess.check_output(["git", "rev-parse", "main"], text=True).strip()
    report = json.dumps(dict(revision=revision, proved=[]))
    print(json.dumps(dict(check_runs=[dict(app=dict(slug="github-actions"), conclusion="success",
                                           output=dict(summary=report))])))
elif "pulls?" in " ".join(args):
    marker = os.getenv("MARKER", "claim:proof:sample.size")
    page = []
    if (remote / "created").exists():
        page.append(dict(number=7, state="open", base=dict(ref="main"), labels=[dict(name=marker)],
                         body=(remote / "body").read_text()))
    print(json.dumps([page]))
elif cmd == "pr create":
    (remote / "created").write_text(" ".join(args))
    (remote / "body").write_text(sys.stdin.read())
    print("https://github.com/org/repo/pull/7")
elif cmd == "pr view":
    print("7" if args[-1] == ".number" else "7 true" if "isDraft" in " ".join(args) else (remote / "body").read_text())
elif cmd == "pr ready":
    (remote / "ready").touch()
else:
    sys.exit(f"Unexpected gh arguments {args}")
""")
        gh.chmod(0o755)
        env = patch.dict(os.environ, PATH=str(base) + os.pathsep + os.environ["PATH"],
                         REAL_GIT=shutil.which("git"), REMOTE=str(remote), UP="origin" if owner == "bloom-directory" else "upstream")
        env.start()
        self.addCleanup(env.stop)
        return remote

    def test_direct_org_claim_and_submit(self):
        remote = self.hosted_setup("bloom-directory")
        self.call("./ltp", "claim", "sample.size")
        self.assertIn("--head sample-size-proof-alice ", (remote / "created").read_text())
        self.assertEqual(self.call("git", "diff", "main", "HEAD"), "")
        self.call("./ltp", "submit", "--no-check")
        self.assertTrue((remote / "ready").exists())

    def test_submit_requires_the_claimed_proof_before_pushing(self):
        # Replace only the expensive replay in the trusted base checkout.
        checker = self.repo / ".github/scripts/accept.py"
        checker.rename(checker.with_name("real_accept.py"))
        checker.write_text("""from real_accept import load_config, MILESTONE_ID
if __name__ == "__main__":
    import os, sys
    args = sys.argv[1:]
    assert args[args.index("--require") + 1] == "claim"
    assert args[args.index("--target") + 1] == "sample"
    key = args[args.index("--obligation") + 1]
    print("Checking", key)
    sys.exit(key not in os.environ["PROVED"].split(","))
""")
        self.call("git", "add", ".github/scripts")
        self.call("git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                  "commit", "--no-gpg-sign", "-am", "Stub proof replay")
        remote = self.hosted_setup("alice")
        docker = remote.parent / "docker"
        docker.write_text("#!/bin/sh\nexit 1\n")
        docker.chmod(0o755)
        self.call("./ltp", "claim", "sample.size")
        branch = self.call("git", "branch", "--show-current").strip()
        initial = self.call("git", "rev-parse", "HEAD")
        self.call("git", "commit", "--allow-empty", "-m", "Candidate")
        with patch.dict(os.environ, LTP_IMAGE="test", PROVED="sample.other"):
            for flags in (["--dry-run"], []):
                output = self.call("./ltp", "submit", *flags, ok=False)
                self.assertIn("Checking sample.size", output)
            self.assertEqual(self.call("git", "--git-dir", str(remote), "rev-parse", branch), initial)
            self.assertFalse((remote / "ready").exists())
            os.environ["PROVED"] = "sample.size"
            self.assertIn("Would push", self.call("./ltp", "submit", "--dry-run"))
            self.assertFalse((remote / "ready").exists())
            self.call("./ltp", "submit")
            self.assertTrue((remote / "ready").exists())

    def test_submit_checks_against_current_main(self):
        checker = self.repo / ".github/scripts/accept.py"
        checker.rename(checker.with_name("real_accept.py"))
        stub = """from real_accept import load_config, MILESTONE_ID
if __name__ == "__main__":
    print("Checked against {}")
"""
        checker.write_text(stub.format("main at claim time"))
        self.call("git", "add", ".github/scripts")
        self.call("git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                  "commit", "--no-gpg-sign", "-am", "Stub proof replay")
        remote = self.hosted_setup("alice")
        docker = remote.parent / "docker"
        docker.write_text("#!/bin/sh\nexit 1\n")
        docker.chmod(0o755)
        self.call("./ltp", "claim", "sample.size")
        # Main moves on after the claim.
        self.call("git", "switch", "main")
        checker.write_text(stub.format("current main"))
        self.call("git", "commit", "-am", "Main moves on")
        self.call(os.environ["REAL_GIT"], "push", "--quiet", str(remote), "main")
        self.call("git", "switch", "-")
        with patch.dict(os.environ, LTP_IMAGE="test"):
            self.assertIn("Checked against current main", self.call("./ltp", "submit", "--dry-run"))

    def test_personal_fork_and_lost_claim(self):
        remote = self.hosted_setup("alice")
        self.call("./ltp", "claim", "sample.size")
        self.assertIn("--head alice:sample-size-proof-alice ", (remote / "created").read_text())
        self.assertIn("Confirmed proof claim for sample.size", self.call("./ltp", "confirm"))
        with patch.dict(os.environ, MARKER="claim-conflict"):
            self.call("./ltp", "confirm", ok=False)
            self.call("./ltp", "submit", "--no-check", ok=False)
        self.assertFalse((remote / "ready").exists())

    def test_unsupported_org_fork_stops_before_branch(self):
        remote = self.hosted_setup("org")
        self.call("./ltp", "claim", "sample.size", ok=False)
        self.assertFalse((remote / "created").exists())
        self.assertEqual(self.call("git", "branch", "--show-current").strip(), "main")

    def test_unrelated_changes_never_pushed(self):
        remote = self.hosted_setup("bloom-directory")
        (self.repo / "notes").write_text("private")
        self.call("./ltp", "claim", "sample.size", ok=False)
        self.call("git", "add", "notes")
        self.call("./ltp", "claim", "sample.size", ok=False)
        self.assertEqual(self.call("git", "branch", "--show-current").strip(), "main")
        self.assertEqual(self.call("git", "diff", "--cached", "--name-only"), "notes\n")
        self.assertFalse((remote / "created").exists())


class HostedBoardTests(unittest.TestCase):
    def hosted(self, checks, head="main-sha", dirty=""):
        responses = ["main-sha", head, dirty, json.dumps({"check_runs": checks}), "[[]]"]
        with patch.object(board, "output", side_effect=responses):
            return board.hosted("owner/repo")

    def test_obsolete_scope_lease_does_not_reserve_a_proof(self):
        targets = {"sample": {"milestones": [{"id": "sample.size", "requires": []}]}}
        pull = dict(number=1, state="open", base=dict(ref="main"), user=dict(login="user"),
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
