from pathlib import Path
from sample_tree import write_tree
import shutil
import subprocess
import tempfile
import unittest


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
