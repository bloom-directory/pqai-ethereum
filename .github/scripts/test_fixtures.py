"""Review fixture provenance and coverage without executing contributor commands."""
import json
import unittest

from accept import load_config, regular_file
from catalogue import ROOT, require


def validate(data, ids):
    for field in ("reference", "command"):
        require(isinstance(data.get(field), str) and data[field].strip(), f"Missing {field}")
    require(data["cases"].keys() == set(ids), "Fixture IDs must match registered milestones")
    kinds = {"positive", "negative", "boundary"}
    for key, cases in data["cases"].items():
        require({case["kind"] for case in cases} == kinds, f"{key}: need positive, negative and boundary cases")
        for case in cases:
            require(case.get("input") is not None and case.get("expected") is not None,
                    f"{key}: need explicit input and expected result")
            if "forbidden" in case:
                require(case["kind"] == "negative" and case["forbidden"] is not None and
                        case["expected"] != case["forbidden"], f"{key}: invalid counterexample")


class FixtureTests(unittest.TestCase):
    def test_registered_fixtures(self):
        for name, target in load_config(ROOT)["targets"].items():
            with self.subTest(name=name):
                path = regular_file(ROOT / "targets" / name / "fixtures.json")
                validate(json.loads(path.read_text()), [m["id"] for m in target["milestones"]])

    def test_missing_or_contradictory_evidence(self):
        rows = [dict(kind=k, input=i, expected=0) for i, k in enumerate(("positive", "boundary", "negative"))]
        data = dict(reference="spec", command="check", cases={"sample.size": rows})
        validate(data, ["sample.size"])
        for bad in [dict(data, reference=""), dict(data, command=" "), dict(data, cases={}),
                    dict(data, cases={"sample.size": rows[:2]}),
                    dict(data, cases={"sample.size": [*rows[:2], dict(rows[2], forbidden=0)]})]:
            with self.subTest(data=bad), self.assertRaises(ValueError):
                validate(bad, ["sample.size"])
