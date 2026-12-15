import unittest
from sample_tree import plan as sample_plan
from accept import load_config
from catalogue import ROOT, read_plan, refresh


class CatalogueTests(unittest.TestCase):
    def test_checked_in_plan_is_current(self):
        self.plan = read_plan()
        self.registry = load_config(ROOT)["targets"]
        refresh(self.plan, self.registry)
        self.assertEqual(read_plan(), self.plan)
        self.assertIn(self.plan["upstream"]["commit"], (ROOT / "README.md").read_text())

    def test_registration_unlocks_scopes_not_proofs(self):
        self.plan = sample_plan()
        registry = {}
        refresh(self.plan, registry)
        items = {m["id"]: m for t in self.plan["targets"] for m in t["milestones"]}
        self.assertEqual(items["sample.size"]["scope"], "ready")
        self.assertEqual(items["sample.header"]["scope"], "waiting")
        registry["sample"] = {"milestones": [{"id": "sample.size", "requires": []}]}
        refresh(self.plan, registry)
        self.assertEqual(items["sample.size"]["scope"], "registered")
        self.assertEqual(items["sample.header"]["scope"], "ready")

    def test_reject_invalid_graphs(self):
        for dependency in ("missing.node", "verifier.execution"):
            plan = sample_plan()
            plan["targets"][0]["milestones"][0]["requires"].append(dependency)
            with self.subTest(dependency=dependency), self.assertRaises(ValueError):
                refresh(plan, {})

    def test_reject_unplanned_contract(self):
        with self.assertRaisesRegex(ValueError, "Unknown milestones"):
            refresh(sample_plan(), {"extra": {"milestones": [{"id": "extra.step", "requires": []}]}})

    def test_retired_ids_cannot_be_reused_or_orphaned(self):
        plan = sample_plan()
        plan["retired"] = {"sample.old": "sample.size"}
        refresh(plan, {})
        for old, new in [("sample.size", "sample.header"), ("sample.old", "sample.unknown"),
                         ("sample.old", "sample.old"), ("sample.old", "other.read")]:
            with self.subTest(old=old, new=new), self.assertRaises(ValueError):
                refresh(dict(plan, retired={old: new}), {})
