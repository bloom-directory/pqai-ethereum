"""Registration and migration checks for target metadata."""
import json
import tempfile
import unittest
from pathlib import Path

from accept import Rejected, load_config, regular_file
from catalogue import ROOT
from sample_tree import write_tree


class ManifestTests(unittest.TestCase):
    def test_registered_adapters(self):
        for name in load_config(ROOT)["targets"]:
            regular_file(ROOT / "targets" / name / "adapter.rs")

    def test_only_historical_replay_accepts_old_registry(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            folder = write_tree(root)
            entries = load_config(root)["targets"]["sample"]["milestones"]
            entries[0].pop("export")
            (folder / "target.toml").unlink()
            (folder / "milestones.json").write_text(json.dumps({"milestones": entries}))
            with self.assertRaises(Rejected):
                load_config(root)
            self.assertEqual(load_config(root, historical=True)["targets"]["sample"]["milestones"], entries)

    def test_strict_manifest(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            path = write_tree(root) / "target.toml"
            text = path.read_text()
            for old, new in [("schema = 1", "schema = true"), ("schema = 1", "schema = 2"),
                             ("theorem", "typo"), ("inputs = 0", "inputs = -1"),
                             ("i64", "unknown"), ("inputs", "arity"), ("op0", " ")]:
                with self.subTest(new=new), self.assertRaises(Rejected):
                    path.write_text(text.replace(old, new))
                    load_config(root)
