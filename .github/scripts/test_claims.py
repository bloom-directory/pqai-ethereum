from pathlib import Path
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
        for folder in (".github", "targets"):
            shutil.copytree(source / folder, self.repo / folder)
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
        self.assertIn("field-k.add", self.call("./ltp", "next"))
        self.assertIn("Obligation: field-k.add", self.call("./ltp", "claim", "field-k.add", "--dry-run"))
        self.assertEqual(self.call("git", "branch", "--show-current").strip(), "main")
        self.call("./ltp", "claim", "field-k.unknown", ok=False)
        self.call("./ltp", "claim", "field-k.add")
        self.assertEqual(self.call("git", "branch", "--show-current").strip(), "claim/field-k.add")
        self.call("./ltp", "claim", "field-k.add", ok=False)
        self.call("./ltp", "claim", "field-k", ok=False)
        self.call("./ltp", "submit", ok=False)
        self.assertEqual(self.call("git", "remote"), "")
