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


class ClaimCommandTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name)
        source = Path(__file__).resolve().parents[2]
        write_tree(self.repo)
        shutil.copytree(source / ".github/scripts", self.repo / ".github/scripts",
                        ignore=shutil.ignore_patterns("__pycache__"))
        shutil.copy(source / "ltp", self.repo)
        self.call("git", "init", "-b", "main")
        self.call("git", "add", ".")
        self.call("git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                  "commit", "--no-gpg-sign", "-m", "Base")

    def call(self, *args, ok=True):
        result = subprocess.run(args, cwd=self.repo, capture_output=True, text=True)
        self.assertEqual(result.returncode == 0, ok, result.stderr)
        return result.stdout

    commands = (("next", "--all"), ("next", "--scope"), ("claim", "sample.size"),
                ("claim", "other.read", "--scope", "--dry-run"), ("confirm",),
                ("submit", "--dry-run"), ("submit", "--no-check"))

    def assert_blocked(self, message):
        for args in self.commands:
            with self.subTest(args=args):
                result = subprocess.run(["./ltp", *args], cwd=self.repo, capture_output=True, text=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(message, result.stderr)
                self.assertEqual(result.stdout, "")
        self.assertEqual(self.call("git", "branch", "--format=%(refname:short)"), "main\n")
        self.assertEqual(self.call("git", "status", "--porcelain"), "")

    def test_missing_or_local_origin(self):
        self.assert_blocked("personal GitHub fork")
        self.call("git", "remote", "add", "origin", str(self.repo))
        self.assert_blocked("personal GitHub fork")
        self.call("python3", "-B", ".github/scripts/board.py", ok=False)
        self.call("git", "remote", "set-url", "origin", "https://github.com/alice/pqai-ethereum")
        self.assert_blocked("configure a remote for bloom-directory/pqai-ethereum")

    def test_github_authentication_required(self):
        remote = self.hosted_setup("alice")
        with patch.dict(os.environ, GH_SIGNED_OUT="1"):
            self.assert_blocked("gh auth login")
        self.assertFalse((remote / "created").exists())

    def test_discovery_and_preview_use_github(self):
        remote = self.hosted_setup("alice")
        self.call("git", "branch", "claim/sample.size")
        self.assertIn("sample.size", self.call("./ltp", "next"))
        self.assertIn("Obligation: sample.size", self.call("./ltp", "claim", "sample.size", "--dry-run"))
        self.assertEqual(self.call("git", "branch", "--show-current").strip(), "main")
        self.assertFalse((remote / "created").exists())
        self.call("./ltp", "claim", "sample.unknown", ok=False)
        self.call("./ltp", "claim", "sample.size", "--scope", "--dry-run", ok=False)
        self.call("./ltp", "claim", "sample", ok=False)
        self.call("./ltp", "claim", "other", "--scope", ok=False)

    def test_planned_scopes_are_separate_from_proofs(self):
        self.hosted_setup("alice")
        self.assertNotIn("other.read", self.call("./ltp", "next"))
        scopes = self.call("./ltp", "next", "--scope", "--all")
        self.assertIn("other.read", scopes)
        self.assertNotIn("verifier.execution", scopes)
        self.call("./ltp", "claim", "other.read", ok=False)
        self.call("./ltp", "claim", "verifier.execution", "--scope", ok=False)
        with patch.dict(os.environ, MARKER="claim:scope:other.read"):
            self.call("./ltp", "claim", "other.read", "--scope")
            self.call("git", "switch", "main")
            self.assertNotIn("other.read", self.call("./ltp", "next", "--scope", "--all"))
            self.call("./ltp", "claim", "other.read", "--scope", ok=False)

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
    fetch)
        [ "$5" = "$UP" ] || exit 1
        # Keep the named remote's fetch rules, redirecting only its URL.
        url=$("$REAL_GIT" remote get-url "$UP") || exit 1
        exec "$REAL_GIT" -c "url.$REMOTE.insteadOf=$url" fetch "$UP" "$6" ;;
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
    if os.getenv("GH_SIGNED_OUT"):
        sys.exit(1)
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
        page.append(dict(number=7, state="open", user=dict(login="alice"), base=dict(ref="main"), labels=[dict(name=marker)],
                         body=(remote / "body").read_bytes().decode()))
    print(json.dumps([page]))
elif cmd == "pr create":
    (remote / "created").write_text(" ".join(args))
    (remote / "body").write_text(sys.stdin.read())
    print("https://github.com/org/repo/pull/7")
elif cmd == "pr view":
    print("7" if args[-1] == ".number" else "7 true" if "isDraft" in " ".join(args) else (remote / "body").read_bytes().decode())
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

    def test_canonical_origin_alone_supports_discovery_and_preview(self):
        remote = self.hosted_setup("bloom-directory")
        self.assertEqual(self.call("git", "remote"), "origin\n")
        for url in ("git@github.com:bloom-directory/pqai-ethereum.git",
                    "https://github.com/bloom-directory/pqai-ethereum",
                    "ssh://git@github.com/bloom-directory/pqai-ethereum.git"):
            with self.subTest(url=url):
                self.call("git", "remote", "set-url", "origin", url)
                self.assertIn("sample.size", self.call("./ltp", "next"))
                preview = self.call("./ltp", "claim", "sample.size", "--dry-run")
                self.assertIn("from origin/main", preview)
                self.assertIn("head sample-size-proof-alice", preview)
        self.assertFalse((remote / "created").exists())

    def test_claim_fetches_main_when_upstream_tracks_only_another_branch(self):
        self.hosted_setup("alice")
        self.call("git", "remote", "set-branches", "upstream", "feature")
        self.call("./ltp", "claim", "sample.size")
        self.assertEqual(self.call("git", "rev-parse", "HEAD^"),
                         self.call("git", "rev-parse", "refs/remotes/upstream/main"))

    def test_submit_accepts_lf_and_crlf_metadata(self):
        remote = self.hosted_setup("alice")
        self.call("./ltp", "claim", "sample.size")
        body = remote / "body"
        lines = body.read_bytes().splitlines()
        for newline in (b"\n", b"\r\n"):
            with self.subTest(newline=newline):
                body.write_bytes(newline.join(lines))
                output = self.call("./ltp", "submit", "--dry-run", "--no-check")
                self.assertIn("sample, proof, draft=true", output)
        self.assertFalse((remote / "ready").exists())

    def test_direct_org_claim_and_submit(self):
        remote = self.hosted_setup("bloom-directory")
        self.call("./ltp", "claim", "sample.size")
        self.assertIn("--head sample-size-proof-alice ", (remote / "created").read_text())
        self.assertIn("Confirmed proof claim for sample.size", self.call("./ltp", "confirm"))
        self.assertEqual(self.call("git", "diff", "main", "HEAD"), "")
        self.call("./ltp", "submit", "--no-check")
        self.assertTrue((remote / "ready").exists())

    def stub_replay(self):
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
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        docker = Path(tmp.name) / "docker"
        docker.write_text("#!/bin/sh\nexit 1\n")
        docker.chmod(0o755)
        env = patch.dict(os.environ, PATH=tmp.name + os.pathsep + os.environ["PATH"], LTP_IMAGE="test")
        env.start()
        self.addCleanup(env.stop)

    def test_accept_without_origin_uses_local_main(self):
        self.stub_replay()
        self.call("git", "switch", "-c", "work")
        (self.repo / ".github/scripts/accept.py").write_text("raise SystemExit(1)")
        with patch.dict(os.environ, PROVED="sample.size"):
            self.assertIn("Checking sample.size", self.call("./ltp", "accept", "sample.size"))

    def test_submit_requires_the_claimed_proof_before_pushing(self):
        self.stub_replay()
        remote = self.hosted_setup("alice")
        self.call("./ltp", "claim", "sample.size")
        branch = self.call("git", "branch", "--show-current").strip()
        initial = self.call("git", "rev-parse", "HEAD")
        self.call("git", "commit", "--allow-empty", "-m", "Candidate")
        with patch.dict(os.environ, PROVED="sample.other"):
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

    def check_submit_against_current_main(self, owner):
        self.stub_replay()
        remote = self.hosted_setup(owner)
        self.call("./ltp", "claim", "sample.size")
        # Advance only the project's main, leaving the contributor checkout stale.
        git = os.environ["REAL_GIT"]
        other = remote.parent / "other"
        self.call(git, "clone", str(remote), str(other))
        checker = other / ".github/scripts/accept.py"
        checker.write_text(checker.read_text().replace("Checking", "Current main checks"))
        self.call(git, "-C", str(other), "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                  "commit", "--no-gpg-sign", "-am", "Main moves on")
        self.call(git, "-C", str(other), "push", "origin", "main")
        with patch.dict(os.environ, PROVED="sample.size"):
            output = self.call("./ltp", "submit", "--dry-run")
            self.assertIn("Current main checks sample.size", output)
            self.assertIn("Would push", output)
        self.assertFalse((remote / "ready").exists())

    def test_submit_checks_against_current_main_on_fork(self):
        self.check_submit_against_current_main("alice")

    def test_submit_checks_against_current_main_on_canonical_origin(self):
        self.check_submit_against_current_main("bloom-directory")

    def test_failed_refresh_stops_submission(self):
        self.stub_replay()
        remote = self.hosted_setup("alice")
        self.call("./ltp", "claim", "sample.size")
        with patch.dict(os.environ, PROVED="sample.size", UP="unavailable"):
            self.assertNotIn("Checking", self.call("./ltp", "submit", ok=False))
        self.assertFalse((remote / "ready").exists())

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
