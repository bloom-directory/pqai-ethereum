import unittest
from accept import load_config
from catalogue import ROOT, read_plan, refresh


class CatalogueTests(unittest.TestCase):
    def setUp(self):
        self.plan = read_plan()
        self.registry = load_config(ROOT)["targets"]

    def test_checked_in_plan_is_current(self):
        refresh(self.plan, self.registry)
        self.assertEqual(read_plan(), self.plan)
        self.assertIn(self.plan["upstream"]["commit"], (ROOT / "README.md").read_text())

    def test_registration_unlocks_scopes_not_proofs(self):
        registry = {}
        refresh(self.plan, registry)
        items = {m["id"]: m for t in self.plan["targets"] for m in t["milestones"]}
        self.assertEqual(items["field-k.add"]["scope"], "ready")
        self.assertEqual(items["field-k.mul"]["scope"], "waiting")
        registry["field-k"] = {"milestones": [{"id": "field-k.add", "requires": []}]}
        refresh(self.plan, registry)
        self.assertEqual(items["field-k.add"]["scope"], "registered")
        self.assertEqual(items["field-k.mul"]["scope"], "ready")

    def test_reject_invalid_graphs(self):
        for dependency in ("missing.node", "verifier.execution"):
            plan = read_plan()
            plan["targets"][0]["milestones"][0]["requires"].append(dependency)
            with self.subTest(dependency=dependency), self.assertRaises(ValueError):
                refresh(plan, {})

    def test_reject_unplanned_contract(self):
        with self.assertRaisesRegex(ValueError, "Unknown milestones"):
            refresh(self.plan, {"extra": {"milestones": [{"id": "extra.step", "requires": []}]}})
