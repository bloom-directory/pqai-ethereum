from pathlib import Path
import json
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
        # Freeze a tiny registry so newly registered scopes do not change these tests.
        plan = json.loads((source / "catalogue.json").read_text())
        plan["targets"] = [t for t in plan["targets"] if t["id"] in {"field-k", "keccak", "verifier"}]
        for target in plan["targets"]:
            target["milestones"] = [m for m in target["milestones"]
                                    if m["id"] in {"field-k.add", "keccak.permute", "verifier.execution"}]
            if target["id"] == "verifier":
                target["milestones"][0]["requires"] = ["field-k.add", "keccak.permute"]
        (self.repo / "catalogue.json").write_text(json.dumps(plan))
        for path in (self.repo / "targets").glob("*/verify.conf"):
            if path.parent.name != "field-k":
                path.unlink()
        (self.repo / "targets/field-k/milestones.json").write_text(json.dumps({"milestones": [
            {"id": "field-k.add", "statement": "add", "theorem": "add_accepted", "requires": []}]}))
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

    def test_planned_scopes_are_separate_from_proofs(self):
        self.assertNotIn("keccak.permute", self.call("./ltp", "next"))
        scopes = self.call("./ltp", "next", "--scope")
        self.assertIn("keccak.permute", scopes)
        self.assertNotIn("verifier.execution", scopes)
        self.call("./ltp", "claim", "keccak.permute", ok=False)
        self.call("./ltp", "claim", "verifier.execution", "--scope", ok=False)
        self.call("./ltp", "claim", "verifier", "--scope", ok=False)
        self.call("./ltp", "claim", "keccak.permute", "--scope")
        self.call("./ltp", "next", "--scope", ok=False)
        self.call("./ltp", "claim", "keccak.permute", "--scope", ok=False)
