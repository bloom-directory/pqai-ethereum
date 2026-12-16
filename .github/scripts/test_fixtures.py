"""Validate the coverage plan. Only the Rust harness executes a reference binding."""
import json
import unittest

from accept import load_config, regular_file
from catalogue import ROOT, require


def validate(data, ids):
    require(data.keys() == set(ids), "Fixture IDs must match registered milestones")
    exports = set()
    for key, plan in data.items():
        for field in ("reference", "export"):
            require(isinstance(plan.get(field), str) and plan[field].strip(), f"{key}: missing {field}")
        require(plan["export"] not in exports, f"{key}: duplicate export")
        exports.add(plan["export"])
        require(plan.get("abi") in ("i64", "buffers"), f"{key}: unknown ABI")
        require(type(plan.get("seed")) is int and 0 <= plan["seed"] < 2**64, f"{key}: invalid seed")
        require(type(plan.get("samples")) is int and plan["samples"] >= 0, f"{key}: invalid samples")
        generators = plan.get("generators")
        require(isinstance(generators, list) and len(generators) == len(set(generators)) and
                set(generators) <= {"upstream", "basis-pairs", "corners", "seeded"}, f"{key}: generators")
        require(("seeded" in generators) == (plan["samples"] > 0), f"{key}: inconsistent sample budget")
        cases = plan.get("examples", [])
        require({c["kind"] for c in cases} == {"positive", "negative", "boundary"},
                f"{key}: need positive, negative and boundary cases")
        errors = plan.get("abi_errors", [])
        require(isinstance(errors, list) and (not errors or plan["abi"] == "buffers"),
                f"{key}: ABI errors require buffer calls")
        names = set()
        for error in errors:
            require(isinstance(error, dict) and error.keys() == {"name", "regions", "expected"},
                    f"{key}: invalid ABI error fixture")
            name, regions, code = error["name"], error["regions"], error["expected"]
            require(isinstance(name, str) and name.strip() and name not in names,
                    f"{key}: missing or duplicate ABI error name")
            names.add(name)
            require(type(code) is int and code in (-1, -2), f"{key}: invalid ABI status")
            require(isinstance(regions, list) and len(regions) == len(cases[0]["input"]) + 2 and
                    all(isinstance(pair, list) and len(pair) == 2 and
                        all(type(x) is int and 0 <= x < 2**32 for x in pair) for pair in regions),
                    f"{key}: expected wasm32 regions for inputs, output and scratch")
        for case in cases:
            require(isinstance(case.get("input"), list) and all(isinstance(i, str) for i in case["input"]),
                    f"{key}: need input buffers")
            if "forbidden" in case:
                require(case["kind"] == "negative" and isinstance(case["forbidden"], str) and
                        case.get("expected") != case["forbidden"], f"{key}: invalid counterexample")


class FixtureTests(unittest.TestCase):
    def test_registered_fixtures(self):
        for name, target in load_config(ROOT)["targets"].items():
            with self.subTest(name=name):
                folder = ROOT / "targets" / name
                regular_file(folder / "adapter.rs")
                validate(json.loads(regular_file(folder / "fixtures.json").read_text()),
                         [m["id"] for m in target["milestones"]])

    def test_missing_or_contradictory_evidence(self):
        rows = [dict(kind=k, input=["00"]) for k in ("positive", "boundary", "negative")]
        data = dict(reference="sample", export="size", abi="buffers", generators=[], seed=1, samples=0, examples=rows)
        validate({"sample.size": data}, ["sample.size"])
        error = dict(name="short", regions=[[0, 24], [24, 8], [32, 0]], expected=-1)
        validate({"sample.size": dict(data, abi_errors=[error])}, ["sample.size"])
        for bad in [dict(abi="i64", abi_errors=[error]), dict(abi_errors=[error, error]),
                    dict(abi_errors=[dict(error, expected=-3)]),
                    dict(abi_errors=[dict(error, regions=[[0, 24], [24, 8]])]),
                    dict(abi_errors=[dict(error, regions=[[0, 24], [24, 8], [2**32, 0]])]),
                    dict(reference=""), dict(export=" "), dict(abi="other"), dict(samples=3),
                    dict(generators=["command"]), dict(examples=rows[:2]),
                    dict(examples=[*rows[:2], dict(rows[2], expected="00", forbidden="00")])]:
            with self.subTest(data=bad), self.assertRaises(ValueError):
                validate({"sample.size": dict(data, **bad)}, ["sample.size"])
