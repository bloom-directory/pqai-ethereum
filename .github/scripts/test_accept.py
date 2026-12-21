from contextlib import redirect_stdout
import hashlib
from io import StringIO
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
import unittest
from sample_tree import write_manifest, write_tree


accept = runpy.run_path(str(Path(__file__).with_name("accept.py")))
Rejected = accept["Rejected"]
REPO = Path(__file__).resolve().parents[2]
ALLOWLIST = [
    "Stdlib.Reals.ClassicalDedekindReals.*",
    "Stdlib.Logic.Classical_Prop.classic",
    "Wasm.simd_execute.SIMD_ops.*_str",
]


class OutputTests(unittest.TestCase):
    def test_markers_and_blocks(self):
        report = accept["parse_output"](
            "@@ stage build\n@@ wasm-tools wasm-tools 1.252.0 (x)\n@@ sha256 cat_bytes abc\n"
            "@@ milestone cat.copy\n"
            "@@ assumptions-begin\nAxioms:\nclassic : forall P, P\n@@ assumptions-end\n"
            "@@ context-begin\n* Axioms:\n    Stdlib.Logic.Classical_Prop.classic\n@@ context-end\n"
            "@@ milestone cat.files\n@@ open cat.files\n"
            "@@ stage done\n", "@@"
        )
        self.assertEqual(report["stage"], "done")
        self.assertEqual(report["sha256"], [("cat_bytes", "abc")])
        self.assertEqual(list(report["milestones"]), ["cat.copy", "cat.files"])
        copy, files = report["milestones"]["cat.copy"], report["milestones"]["cat.files"]
        self.assertEqual(copy["assumptions"], ["Axioms:", "classic : forall P, P"])
        self.assertFalse(copy["open"])
        self.assertTrue(files["open"])
        self.assertIsNone(files["assumptions"])

    def test_unmarked_lines_are_content(self):
        # Accept.v elaborates the submission's theorem name, so a tactic can
        # print to stdout while Print Assumptions runs. Without the mark, a
        # printed marker is just another line of the block.
        report = accept["parse_output"](
            "@@run milestone m\n@@run assumptions-begin\n"
            "@@ assumptions-end\nAxioms:\ncheat : False\n@@run assumptions-end\n", "@@run"
        )
        assumptions = report["milestones"]["m"]["assumptions"]
        self.assertEqual(assumptions, ["@@ assumptions-end", "Axioms:", "cheat : False"])
        with self.assertRaises(Rejected):
            accept["printed_assumptions"](assumptions)

    def test_printed_assumptions_reads_names_and_skips_types(self):
        names = accept["printed_assumptions"]([
            "Axioms:",
            "ClassicalDedekindReals.sig_forall_dec :",
            "  forall P : nat -> Prop,",
            "Classical_Prop.classic : forall P : Prop, P \\/ ~ P",
        ])
        self.assertEqual(names, ["ClassicalDedekindReals.sig_forall_dec", "Classical_Prop.classic"])
        self.assertEqual(accept["printed_assumptions"](["Closed under the global context"]), [])

    def test_printed_assumptions_rejects_other_sections(self):
        for header in ("Section Variables:", "Constants/Inductives relying on type-in-type:"):
            with self.subTest(header=header), self.assertRaises(Rejected):
                accept["printed_assumptions"]([header, "x : nat"])

    def test_checker_context_must_be_safe(self):
        safe = [
            "", "CONTEXT SUMMARY", "===============",
            "* Theory: Set is predicative", "  ",
            "* Axioms:", "    Stdlib.Logic.Classical_Prop.classic",
            "* Constants/Inductives relying on type-in-type: <none>",
        ]
        self.assertEqual(accept["checked_axioms"](safe), ["Stdlib.Logic.Classical_Prop.classic"])
        for unsafe in (
            ["* Constants/Inductives relying on type-in-type:", "    RootIO.Root.bad"],
            ["* Theory: Set is impredicative"],
            ["* Inductives whose positivity is assumed:", "    RootIO.Root.Bad"],
        ):
            with self.subTest(unsafe=unsafe), self.assertRaises(Rejected):
                accept["checked_axioms"](unsafe)

    def test_assumptions_resolve_to_allowlisted_full_names(self):
        checked = ["Stdlib.Logic.Classical_Prop.classic", "Wasm.simd_execute.SIMD_ops.app_vunop_str"]
        self.assertEqual(
            accept["check_assumptions"](["Classical_Prop.classic", "SIMD_ops.app_vunop_str"], checked, ALLOWLIST),
            sorted(checked),
        )

    def test_local_axiom_cannot_hide_behind_an_allowlisted_short_name(self):
        checked = ["Stdlib.Logic.Classical_Prop.classic", "RootIO.Cheat.Classical_Prop.classic"]
        with self.assertRaisesRegex(Rejected, "RootIO.Cheat"):
            accept["check_assumptions"](["Classical_Prop.classic"], checked, ALLOWLIST)

    def test_unknown_or_unresolved_axioms_are_rejected(self):
        with self.assertRaisesRegex(Rejected, "not in"):
            accept["check_assumptions"](["cheat"], ["RootIO.Root.cheat"], ALLOWLIST)
        with self.assertRaisesRegex(Rejected, "resolve"):
            accept["check_assumptions"](["cheat"], [], ALLOWLIST)


class BundleTests(unittest.TestCase):
    def setUp(self):
        self.wasm = b"\x00asm\x01\x00\x00\x00"
        self.digest = hashlib.sha256(self.wasm).hexdigest()
        self.target = {
            "proof": "Sample",
            "statement": "Specs.SampleContract.accepted",
            "contracts": [{"module": "SampleContract", "path": "targets/sample/Contract.v"}],
            "artifacts": [{"name": "bytes", "wat": "targets/sample/sample.wat"}],
            "milestones": [{"id": "sample.all", "statement": "all", "theorem": "all_accepted",
                            "requires": []}],
        }
        self.report = accept["parse_output"](
            f"@@ wasm-tools wasm-tools 1.252.0\n@@ sha256 bytes {self.digest}\n"
            f"@@ wasm bytes {self.wasm.hex()}\n@@ stage done\n", "@@"
        )
        self.report["axioms"] = []
        self.report.update(proved=["sample.all"], open=[], all_milestones_proved=True,
                           milestones={"sample.all": {"open": False, "axioms": []}})

    def test_bundle_contains_the_checked_bytes_for_a_registered_target(self):
        self.report["checked_wasm"] = accept["bundle_target"](self.target, self.report)
        config = {"namespace": "RootIO", "targets": {"sample": self.target}}
        with tempfile.TemporaryDirectory() as directory:
            bundle = Path(directory) / "bundle"
            accept["write_bundle"](bundle, "revision", "image", config, {"sample": self.report})
            manifest = json.loads((bundle / "manifest.json").read_text())
            self.assertEqual(manifest["revision"], "revision")
            self.assertEqual(manifest["checker_image_id"], "image")
            entry = manifest["targets"]["sample"]
            self.assertTrue(entry["accepted"])
            self.assertEqual(entry["milestones"][0]["theorem"], "RootIO.Sample.all_accepted")
            self.assertEqual(entry["milestones"][0]["status"], "proved")
            artifact = entry["artifacts"][0]
            self.assertEqual(artifact["sha256"], self.digest)
            self.assertEqual((bundle / artifact["file"]).read_bytes(), self.wasm)

    def test_bundle_rejects_missing_duplicate_or_changed_bytes(self):
        for wasm in ([], self.report["wasm"] * 2, [("bytes", "ff")], [("bytes", "invalid")]):
            with self.subTest(wasm=wasm), self.assertRaises(Rejected):
                accept["bundle_target"](self.target, {**self.report, "wasm": wasm})


def milestone(target, statement):
    return {"id": f"{target}.{statement}", "statement": statement,
            "theorem": f"{statement}_accepted", "requires": []}


class GenerationTests(unittest.TestCase):
    # Synthetic fixtures exercise both single- and multi-artifact targets.
    def setUp(self):
        self.config = {"namespace": "RootIO"}
        base = """source targets/root
contract RootContract targets/root/Contract.v
artifact root_bytes targets/root/root.wat
"""
        self.root = accept["parse_target"](
            base + "proof Root\nstatement Specs.RootContract.accepted", "fixture")
        self.cat = accept["parse_target"](base + """proof Cat
statement Specs.CatContract.accepted
source targets/cat
contract CatContract targets/cat/Contract.v
artifact cat_bytes targets/cat/cat.wat
""", "fixture")
        self.cat["milestones"] = [milestone("cat", "copy")]
        self.root["milestones"] = [milestone("root", "io"), milestone("root", "exit")]

    def test_accept_requires_the_exact_type(self):
        text = accept["accept_file"](self.config, self.cat, self.cat["milestones"][0])
        self.assertIn("let found := type of RootIO.Cat.copy_accepted in", text)
        self.assertIn(
            "constr_eq found (Specs.CatContract.copy "
            "RootIO.ArtifactBytes.root_bytes RootIO.ArtifactBytes.cat_bytes)", text)
        self.assertIn("Print Assumptions accepted_proof.", text)

    def test_proofs_cannot_mention_a_headline(self):
        found = lambda text: bool(accept["HEADLINE"].search(accept["rocq_code"](text)))
        for text in ("Theorem x : CatContract.accepted a b.", "apply accepted.",
                     "exact RootContract.accepted.", 'Definition q := "a""b" ++ accepted.',
                     # Rocq reads CatContract .accepted as CatContract.accepted, and 1accepted as 1 accepted.
                     "exact CatContract .accepted.", "exact 1accepted."):
            with self.subTest(text=text):
                self.assertTrue(found(text))
        for text in ("Theorem copy_accepted : CatContract.copy a b.", "Lemma accepted_ok : True.",
                     "(* accepted (* nested accepted *) *) Definition y := 1.",
                     'Definition s := "accepted".', '(* "*)" accepted *) Definition z := 1.'):
            with self.subTest(text=text):
                self.assertFalse(found(text))

    def test_current_proofs_mention_no_headline(self):
        for path in sorted((REPO / "targets").glob("*/*.v")):
            if path.name != "Contract.v":
                with self.subTest(path=path):
                    self.assertIsNone(accept["HEADLINE"].search(accept["rocq_code"](path.read_text())))

    def test_a_milestone_cannot_use_the_headline_as_its_statement(self):
        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory) / "targets" / "sample"
            folder.mkdir(parents=True)
            entry = {"id": "sample.all", "statement": "accepted", "theorem": "all_accepted"}
            write_manifest(folder, [entry])
            with self.assertRaisesRegex(Rejected, "its own statement"):
                accept["load_milestones"](Path(directory), "sample")
            entry["statement"] = "all"
            write_manifest(folder, [entry])
            self.assertEqual(accept["load_milestones"](Path(directory), "sample")[0]["statement"], "all")

    def test_root_milestone_names_its_own_statement_and_theorem(self):
        text = accept["accept_file"](self.config, self.root, self.root["milestones"][0])
        self.assertIn("type of RootIO.Root.io_accepted", text)
        self.assertIn("constr_eq found (Specs.RootContract.io RootIO.ArtifactBytes.root_bytes)", text)

    def test_headline_must_be_the_conjunction_in_order(self):
        target = {
            "statement": "Specs.RootContract.accepted",
            "contracts": [{"module": "RootContract", "path": "targets/root/Contract.v"}],
            "artifacts": [{"name": "root_bytes", "wat": "targets/root/root.wat"}],
            "milestones": [{"statement": "io"}, {"statement": "exit"}],
        }
        text = accept["headline_file"](target)
        self.assertIn("forall (b0 : list Byte.byte), Specs.RootContract.accepted b0 <-> "
                      "(Specs.RootContract.io b0 /\\ Specs.RootContract.exit b0)", text)
        self.assertIn("fun b0 => iff_refl _", text)
        self.assertIn("forall (b0 : list Byte.byte) (b1 : list Byte.byte), "
                      "Specs.CatContract.accepted b0 b1 <-> (Specs.CatContract.copy b0 b1)",
                      accept["headline_file"](self.cat))
        two = {**self.cat, "milestones": [milestone("cat", "copy"), milestone("cat", "files")]}
        self.assertIn("Specs.CatContract.accepted b0 b1 <-> "
                      "(Specs.CatContract.copy b0 b1 /\\ Specs.CatContract.files b0 b1)",
                      accept["headline_file"](two))

    def test_adding_an_artifact_preserves_the_original_type(self):
        first, second = self.root["milestones"]
        first["artifacts"] = ["root_bytes"]
        original = accept["accept_file"](self.config, self.root, first)
        self.root["artifacts"].append({"name": "extra", "wat": "targets/root/extra.wat"})
        self.assertEqual(accept["accept_file"](self.config, self.root, first), original)
        self.assertIn("RootContract.io b0 /\\ Specs.RootContract.exit b0 b1",
                      accept["headline_file"](self.root))
        for invalid in ([], ["missing"], ["extra", "extra"]):
            with self.assertRaises(Rejected):
                accept["bound_artifacts"](self.root, {**second, "artifacts": invalid})

    def test_probe_output_is_discarded(self):
        script = accept["driver"](self.config, self.root, mark="@@")
        self.assertIn('rocq compile -q "$@" trusted/Has0.v >/dev/null 2>&1', script)
        self.assertIn("printf '@@ milestone %s\\n' root.io", script)
        self.assertIn("printf '@@ open %s\\n' root.io", script)

    def test_submission_output_goes_to_stderr(self):
        script = accept["driver"](self.config, self.cat, mark="@@")
        self.assertIn('compile_proof "$@" >&2', script)
        for line in script.splitlines():
            if "rocq compile" in line and "trusted/Accept" not in line and "trusted/Has" not in line:
                self.assertTrue(line.rstrip().endswith(">&2"), line)

    def test_sources_skip_contract_and_artifact_bytes(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            folder = root / "targets" / "root"
            folder.mkdir(parents=True)
            for name in ("Contract.v", "ArtifactBytes.v", "Root.v", "Steps.v", "notes.md"):
                (folder / name).write_text("")
            target = {"sources": ["targets/root"]}
            self.assertEqual(sorted(accept["proof_sources"](root, target)), ["Root.v", "Steps.v"])
            (folder / "Link.v").symlink_to(folder / "Root.v")
            with self.assertRaisesRegex(Rejected, "regular file"):
                accept["proof_sources"](root, target)

    def test_duplicate_file_names_are_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for folder in ("a", "b"):
                (root / folder).mkdir()
                (root / folder / "Root.v").write_text("")
            with self.assertRaisesRegex(Rejected, "another source folder"):
                accept["proof_sources"](root, {"sources": ["a", "b"]})

    def test_proofs_cannot_use_elpi_hierarchy_builder_or_ml_modules(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "a").mkdir()
            proof = root / "a" / "Root.v"
            for text in ("From elpi Require Import elpi.", "Elpi Tactic t.", "Ltac go := elpi t.",
                         "Require Import elpi.apps.derive.", 'Declare ML Module "pkg.plugin".',
                         "Declare\n  ML Module (* x *) \"a\".", "From HB Require Import structures.",
                         "Require Import HB.structures.", "HB.instance Definition _ := x.",
                         # Rocq reads HB .structures as HB.structures, and 1elpi as 1 elpi.
                         "Require Import HB .structures.", "Ltac go := do 1elpi t.",
                         "Elpi Accumulate lp:{{ }}.", "Check x:{{ }}."):
                with self.subTest(text=text):
                    proof.write_text(text)
                    with self.assertRaisesRegex(Rejected, "can't use Elpi, Hierarchy Builder or ML modules"):
                        accept["proof_sources"](root, {"sources": ["a"]})
            # A comment can't join two tokens, and a notation symbol can't hide what follows it.
            for text in ("Elpi(**)Tactic t.", "Elpi(**)Accumulate lp:{{ }}.",
                         "From(**)elpi(**)Require Import(**)elpi(**).",
                         'Declare(**)ML Module "rocq-elpi.elpi".',
                         "From(**)HB Require Import structures.", "Ltac go := do 1(**)elpi t.",
                         "Require Import HB(**).structures.",
                         'Notation "x +(* y" := (x + y) (at level 50).\nCheck 1 +(* 2.\n'
                         "From elpi Require Import elpi."):
                with self.subTest(text=text):
                    proof.write_text(text)
                    with self.assertRaises(Rejected):
                        accept["proof_sources"](root, {"sources": ["a"]})
            for text in ("(* elpi *) Definition y := 1.", 'Definition s := "elpi".',
                         "Lemma helpi : True.", "Definition elpis := 1.", "Declare Scope k_scope.",
                         "intros HA HB. exact HB.", "destruct HB as [x y].", "Lemma HBx : True.",
                         "exact (HB.1)."):
                with self.subTest(text=text):
                    proof.write_text(text)
                    self.assertEqual(list(accept["proof_sources"](root, {"sources": ["a"]})), ["Root.v"])

    def test_comments_and_strings_must_start_a_token(self):
        with self.assertRaisesRegex(Rejected, "line 2: put a space before"):
            accept["rocq_code"]('Notation "x +(* y" := (x + y) (at level 50).\nCheck 1 +(* 2.')
        for text in ("exact(**)accepted.", 'Definition s := f"x".', 'Check ("x").', "Check 1+(* c *)2."):
            with self.subTest(text=text):
                with self.assertRaisesRegex(Rejected, "put a space before"):
                    accept["rocq_code"](text)
        for text in ("(* start *)Definition x := 1.", 'Definition s := "a" ++ "b".',
                     'Definition s := "a""b".', "(* a *)(* b *) Definition x := 1.",
                     'Definition s := "x"(* c *).', "(* (* nested *) *)",
                     '(* "*)" *) Definition z := 1.'):
            with self.subTest(text=text):
                accept["rocq_code"](text)

    def test_current_proofs_use_no_plugins(self):
        for path in sorted((REPO / "targets").glob("*/*.v")):
            if path.name != "Contract.v":
                with self.subTest(path=path):
                    self.assertIsNone(accept["PLUGIN"].search(accept["rocq_code"](path.read_text())))


SAMPLE_HEADER = """From Stdlib Require Import List.
From PQAI Require Import ArtifactBytes.
From Specs Require Import SampleContract.
"""

CHEATS = {
    "weaker type": {
        "targets/sample/Sample.v": SAMPLE_HEADER + """Theorem size_accepted : True.
Proof. exact I. Qed.
""",
    },
    "axiom in a separate file": {
        "targets/sample/Cheat.v": SAMPLE_HEADER + "Axiom cheat : SampleContract.size sample_bytes.\n",
        "targets/sample/Sample.v": SAMPLE_HEADER + """From PQAI Require Import Cheat.
Theorem size_accepted : SampleContract.size sample_bytes.
Proof. exact cheat. Qed.
""",
    },
    "axiom named like an allowlisted one": {
        "targets/sample/Cheat.v": SAMPLE_HEADER + """Module Classical_Prop.
Axiom classic : SampleContract.size sample_bytes.
End Classical_Prop.
""",
        "targets/sample/Sample.v": SAMPLE_HEADER + """From PQAI Require Import Cheat.
Theorem size_accepted : SampleContract.size sample_bytes.
Proof. exact Classical_Prop.classic. Qed.
""",
    },
    "milestone theorem missing": {
        "targets/sample/Sample.v": SAMPLE_HEADER + "Definition unrelated := 0.\n",
    },
    "admitted proof": {
        "targets/sample/Sample.v": SAMPLE_HEADER + """Theorem size_accepted : SampleContract.size sample_bytes.
Proof. Admitted.
""",
    },
    "forged assumptions marker": {
        "targets/sample/Sample.v": SAMPLE_HEADER + """Set Warnings "-declaration-outside-section".
Hypothesis cheat : False.
Definition forged : SampleContract.size sample_bytes := match cheat with end.
Notation size_accepted := ltac:(idtac "@@ assumptions-end"; exact forged) (only parsing).
""",
    },
    "weakened Contract.v in the submission": {
        "targets/sample/Contract.v": """From Stdlib Require Import List Strings.Byte.
Definition size (sample_bytes : list Byte.byte) : Prop := True.
Definition accepted (sample_bytes : list Byte.byte) : Prop := size sample_bytes.
""",
        "targets/sample/Sample.v": SAMPLE_HEADER + """Theorem size_accepted : SampleContract.size sample_bytes.
Proof. exact I. Qed.
""",
    },
}


FAKE_WASM_TOOLS = """#!/bin/sh
case "$1" in
    --version) echo "wasm-tools 1.252.0 (fake)" ;;
    parse) cp "$2" "$4" ;;
esac
"""

# Stands in for Rocq. `rocq dep` lists the proof files it's given. A Has<n>.v
# probe compiles when the theorem it checks is in FAKE_THEOREMS. An
# Accept<n>.v fails for a theorem in FAKE_WRONG and otherwise prints one
# allowlisted axiom, as Print Assumptions would.
FAKE_ROCQ = r"""#!/bin/sh
command=$1; shift
for last; do :; done
if [ "$command" = dep ]; then
    for arg; do case "$arg" in proof/*.v) printf '%s ' "$arg" ;; esac; done
    echo; exit 0
fi
case "$last" in
    trusted/Has*.v)
        theorem=$(sed -n 's/^Check .*\.\([A-Za-z_0-9]*\)\.$/\1/p' "$last")
        case ",$FAKE_THEOREMS," in *",$theorem,"*) exit 0 ;; *) echo "not found" >&2; exit 1 ;; esac ;;
    trusted/Accept*.v)
        theorem=$(sed -n 's/^Definition accepted_proof : .* := .*\.\([A-Za-z_0-9]*\)\.$/\1/p' "$last")
        case ",$FAKE_WRONG," in *",$theorem,"*) echo "type mismatch" >&2; exit 1 ;; esac
        printf '%s\n' 'Axioms:' 'Classical_Prop.classic : forall P : Prop, P \\/ ~ P' ;;
esac
"""

FAKE_ROCQCHK = """#!/bin/sh
printf '%s\\n' 'CONTEXT SUMMARY' '===============' '' '* Theory: Set is predicative' '' \\
    '* Axioms:' '    Stdlib.Logic.Classical_Prop.classic'
"""


class FakeToolchainTests(unittest.TestCase):
    """Run the generated driver with stand-ins for Rocq and wasm-tools, to
    check the milestone markers end to end without the checker image."""

    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        root = Path(self.directory.name)
        self.tree = root / "tree"
        folder = self.tree / "targets" / "sample"
        folder.mkdir(parents=True)
        (self.tree / ".github").mkdir()
        (self.tree / ".github" / "verify.conf").write_text(
            "namespace RootIO\nwasm_tools 1.252.0\n"
            "wasmcert_revision 0123456789012345678901234567890123456789\n"
        )
        (folder / "verify.conf").write_text(
            "proof Sample\nstatement Specs.SampleContract.accepted\nsource targets/sample\n"
            "contract SampleContract targets/sample/Contract.v\n"
            "artifact sample_bytes targets/sample/sample.wat\n"
        )
        write_manifest(folder, [
            {"id": "sample.first", "title": "", "summary": "", "statement": "first",
             "theorem": "first_accepted", "requires": []},
            {"id": "sample.second", "title": "", "summary": "", "statement": "second",
             "theorem": "second_accepted", "requires": ["sample.first"]},
        ])
        (folder / "Contract.v").write_text("")
        (folder / "Sample.v").write_text("")
        (folder / "sample.wat").write_text("(module)")
        bin_dir = root / "bin"
        bin_dir.mkdir()
        for name, text in (("wasm-tools", FAKE_WASM_TOOLS), ("rocq", FAKE_ROCQ), ("rocqchk", FAKE_ROCQCHK)):
            (bin_dir / name).write_text(text)
            (bin_dir / name).chmod(0o755)
        self.environment = {"PATH": f"{bin_dir}:{os.environ['PATH']}", "WASMCERT": str(root),
                            "FAKE_THEOREMS": "", "FAKE_WRONG": ""}
        self.saved = {key: os.environ.get(key) for key in self.environment}
        self.config = accept["load_config"](self.tree)

    def tearDown(self):
        for key, value in self.saved.items():
            if value is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = value
        self.directory.cleanup()

    def check(self, theorems, wrong=""):
        os.environ.update({**self.environment, "FAKE_THEOREMS": theorems, "FAKE_WRONG": wrong})
        return accept["check_target"](self.config, "sample", self.tree, self.tree, None, False, ALLOWLIST)

    def test_missing_provider_does_not_block_independent_proof_or_earn_credit(self):
        target = self.config["targets"]["sample"]
        target["milestones"][0]["artifacts"] = ["sample_bytes"]
        target["artifacts"].insert(0, dict(name="extra", wat="targets/other/extra.wat"))
        report = self.check("first_accepted")
        self.assertEqual(report["proved"], ["sample.first"])
        self.assertEqual(report["staged"], target["artifacts"][1:])
        with self.assertRaisesRegex(Rejected, "sample.second lacks targets/other/extra.wat"):
            self.check("first_accepted,second_accepted")

    def test_every_milestone_proved_accepts_the_target(self):
        report = self.check("first_accepted,second_accepted")
        self.assertEqual(report["proved"], ["sample.first", "sample.second"])
        self.assertEqual(report["open"], [])
        self.assertTrue(report["all_milestones_proved"])
        self.assertEqual(report["axioms"], ["Stdlib.Logic.Classical_Prop.classic"])

    def test_a_milestone_without_its_theorem_is_open(self):
        report = self.check("first_accepted")
        self.assertEqual(report["proved"], ["sample.first"])
        self.assertEqual(report["open"], ["sample.second"])
        self.assertFalse(report["all_milestones_proved"])
        self.assertEqual(self.check("")["open"], ["sample.first", "sample.second"])

    def test_a_defined_theorem_that_does_not_check_is_rejected(self):
        with self.assertRaisesRegex(Rejected, "exactly the contract's type for sample.second"):
            self.check("first_accepted,second_accepted", wrong="second_accepted")

    def test_first_proof_uses_scope_without_placeholder_inputs(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory) / "scope"
            shutil.copytree(self.tree, base)
            target = base / "targets" / "sample"
            (target / "Sample.v").unlink()
            (target / "sample.wat").unlink()
            (base / ".github" / "assumptions-allowlist.txt").write_text("\n".join(ALLOWLIST))
            os.environ.update({**self.environment, "FAKE_THEOREMS": "first_accepted"})
            scoped = accept["check_target"](self.config, "sample", base, base, None, False, ALLOWLIST,
                                            allow_scope=True)
            self.assertTrue(scoped["scope_only"])
            self.assertEqual(scoped["proved"], [])
            self.assertEqual(scoped["open"], ["sample.first", "sample.second"])
            self.assertEqual(scoped["sha256"], [])
            bundle = Path(directory) / "bundle"
            accept["write_bundle"](bundle, "a" * 40, "image", self.config, {
                "sample": {**scoped, "checked_wasm": {}},
            })
            published = json.loads((bundle / "manifest.json").read_text())["targets"]["sample"]
            self.assertEqual(published["artifacts"], [])
            self.assertEqual([entry["status"] for entry in published["milestones"]], ["open", "open"])

            args = ["--trusted", str(base), "--submission", str(self.tree), "--target", "sample", "--require", "claim"]
            output = StringIO()
            with redirect_stdout(output):
                self.assertEqual(accept["main"]([*args, "--obligation", "sample.first"]), 0)
                self.assertEqual(accept["main"]([*args, "--obligation", "sample.second"]), 1)
            self.assertIn("sample: base branch proves no milestones", output.getvalue())
            self.assertIn("Not proved: sample.second", output.getvalue())

            output = StringIO()
            with redirect_stdout(output):
                self.assertEqual(accept["main"](["--trusted", str(base), "--submission", str(base),
                                                 "--list-replayable"]), 0)
            self.assertEqual(output.getvalue(), "")

            (target / "sample.wat").write_text("(module)")
            with self.assertRaisesRegex(Rejected, "Missing proof module"):
                accept["check_target"](self.config, "sample", base, base, None, False, ALLOWLIST, allow_scope=True)
            (target / "sample.wat").unlink()
            (target / "Sample.v").write_text("")
            with self.assertRaisesRegex(Rejected, "sample.wat must be a regular file"):
                accept["check_target"](self.config, "sample", base, base, None, False, ALLOWLIST, allow_scope=True)

    def test_previous_proof_cannot_disappear_on_replay(self):
        (self.tree / ".github/assumptions-allowlist.txt").write_text("\n".join(ALLOWLIST))
        (self.tree / "catalogue.json").write_text("{}")
        os.environ.update({**self.environment, "FAKE_THEOREMS": "first_accepted"})
        with self.assertRaisesRegex(Rejected, "Not proved: sample.first"):
            accept["preserve_proofs"](self.tree, self.tree, {"sample": {"proved": []}}, None, False)

    def test_retirement_needs_overlap_and_preserves_history(self):
        check = accept["check_retirements"]
        change = {"sample.first": "sample.second"}
        both = {"sample.first", "sample.second"}
        successor = {"sample.second"}
        check({}, change, both, successor)
        check(change, change, successor, successor)
        for args in [(change, {}, successor, successor), ({}, change, both, set()),
                     ({}, change, {"sample.first"}, successor), ({}, change, successor, successor),
                     ({}, {"sample.first": "other.second"}, both | {"other.second"}, {"other.second"})]:
            with self.subTest(args=args), self.assertRaises(Rejected):
                check(*args)

    def test_required_proof_must_be_present(self):
        check = accept["check_dependencies"]
        with self.assertRaisesRegex(Rejected, "sample.first"):
            check(self.config, {"sample": {"proved": ["sample.second"]}})
        check(self.config, {"sample": {"proved": ["sample.first", "sample.second"]}})

    def test_workspace_bindings(self):
        consumer = self.tree / "targets/consumer"
        consumer.mkdir()
        write_manifest(consumer, [
            milestone("consumer", "use")])
        registry = consumer / "verify.conf"
        config = ("proof Use\nstatement Specs.Use.accepted\nsource targets/consumer\n"
                  "contract Use targets/consumer/Contract.v\nartifact own targets/consumer/use.wat\n")
        for change, error in [
            (config.replace("contract Use", "contract SampleContract"), "Conflicting contract"),
            (config.replace("artifact own", "artifact sample_bytes"), "Conflicting artifact"),
            (config.replace("proof Use", "proof Sample"), "Conflicting proof"),
            (config + "artifact alias targets/sample/sample.wat\n", "Conflicting artifact path"),
            (config + "artifact extra targets/consumer/more.wat\n", "exactly one owned"),
            (config.replace("targets/consumer/use.wat", "targets/sample/other.wat"), "exactly one owned"),
        ]:
            with self.subTest(change=change), self.assertRaisesRegex(Rejected, error):
                registry.write_text(change)
                accept["load_config"](self.tree)

        registry.write_text(config + "source targets/sample\n"
                            "contract SampleContract targets/sample/Contract.v\n"
                            "artifact sample_bytes targets/sample/sample.wat\n")
        accept["load_config"](self.tree)
        (consumer / "Helper.v").write_text("")
        (self.tree / "targets/sample/Helper.v").write_text("")
        registry.write_text(config)
        with self.assertRaisesRegex(Rejected, "Conflicting proof Helper"):
            accept["load_config"](self.tree)

    def test_cross_target_artifact_and_credit(self):
        consumer = self.tree / "targets/consumer"
        consumer.mkdir()
        write_manifest(consumer, [
            {**milestone("consumer", "use"), "requires": ["sample.first"]}])
        registry = consumer / "verify.conf"
        registry.write_text("proof Use\nstatement Specs.Use.accepted\nsource targets/consumer\n"
                            "contract Use targets/consumer/Contract.v\nartifact own targets/consumer/use.wat\n")
        with self.assertRaisesRegex(Rejected, "include targets/sample/sample.wat"):
            accept["load_config"](self.tree)
        registry.write_text(registry.read_text() + "artifact sample_bytes targets/sample/sample.wat\n")
        config = accept["load_config"](self.tree)
        reports = {"consumer": {"proved": ["consumer.use"]}, "sample": {"proved": []}}
        with self.assertRaisesRegex(Rejected, "sample.first"):
            accept["check_dependencies"](config, reports)
        reports["sample"]["proved"].append("sample.first")
        accept["check_dependencies"](config, reports)

    def test_prepare_uses_trusted_manifest(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            submission = root / "submission"
            shutil.copytree(self.tree, submission)
            (submission / "targets/sample/verify.conf").write_text("proof Different\n")
            accepted = root / "accepted"
            accepted.mkdir()
            accept["prepare"](accepted, self.config, "sample", self.tree, submission, mark="@@")
            self.assertIn("RootIO.Sample", (accepted / "trusted/Accept0.v").read_text())

    def test_claimed_and_base_milestones_are_required(self):
        target = self.config["targets"]["sample"]
        required = accept["required_milestones"]
        self.assertEqual(required(target, "sample.second", []), ["sample.second"])
        self.assertEqual(required(target, "sample.second", ["sample.first"]), ["sample.first", "sample.second"])
        with self.assertRaises(Rejected):
            required(target, "", ["sample.first"])
        accept["check_required"]({"proved": ["sample.second"]}, [], claim=True)
        with self.assertRaisesRegex(Rejected, "at least one milestone"):
            accept["check_required"]({"proved": []}, [], claim=True)
        with self.assertRaisesRegex(Rejected, "Land its scope first"):
            required(target, "sample.third", [])
        report = self.check("second_accepted")
        accept["check_required"](report, required(target, "sample.second", []))
        with self.assertRaisesRegex(Rejected, "Not proved: sample.first"):
            accept["check_required"](report, required(target, "sample.second", ["sample.first"]))


class MilestoneRegistryTests(unittest.TestCase):
    def registry(self, milestones):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        folder = Path(directory.name) / "targets" / "root"
        folder.mkdir(parents=True)
        write_manifest(folder, milestones)
        return Path(directory.name)

    def test_every_registered_target_lists_its_milestones(self):
        config = accept["load_config"](REPO)
        for name, target in config["targets"].items():
            with self.subTest(target=name):
                self.assertTrue(all(entry["id"].startswith(name + ".") for entry in target["milestones"]))
        self.assertTrue(config["targets"])

    def test_bad_milestones_are_rejected(self):
        good = {"id": "root.io", "statement": "io", "theorem": "io_accepted", "requires": []}
        for milestones in (
            [],
            [{**good, "id": "cat.copy"}],
            [{**good, "id": "root.IO"}],
            [{**good, "statement": "io b"}],
            [{**good, "theorem": "Root.io_accepted"}],
            [good, {**good, "id": "root.exit"}],
            [{**good, "requires": "root.args"}],
        ):
            with self.subTest(milestones=milestones), self.assertRaises(Rejected):
                accept["load_milestones"](self.registry(milestones), "root")
        loaded, = accept["load_milestones"](self.registry([good]), "root")
        self.assertEqual(loaded.pop("export")["name"], "op0")
        self.assertEqual(loaded, good)


def toolchain_ready():
    return bool(os.environ.get("WASMCERT")) and all(
        shutil.which(tool) for tool in ("rocq", "rocqchk", "wasm-tools"))


@unittest.skipUnless(toolchain_ready(), "needs WASMCERT, Rocq and wasm-tools")
class ReplayTests(unittest.TestCase):
    def test_registered_scopes_and_proofs(self):
        config = accept["load_config"](REPO)
        for name in config["targets"]:
            with self.subTest(target=name):
                report = accept["check_target"](config, name, REPO, REPO, None, False,
                                                accept["load_allowlist"](REPO), allow_scope=True)
                self.assertTrue(report["scope_only"] or report["proved"])

    def check(self, changes):
        with tempfile.TemporaryDirectory() as directory:
            trusted, submission = Path(directory) / "base", Path(directory) / "submission"
            write_tree(trusted)
            folder = write_tree(submission)
            (folder / "sample.wat").write_text("(module)")
            for path, text in changes.items():
                (submission / path).write_text(text)
            config = accept["load_config"](trusted)
            report = accept["check_target"](config, "sample", trusted, submission, None, True,
                                            accept["load_allowlist"](REPO))
            accept["check_required"](report, ["sample.size"])

    def test_valid_proof_is_accepted(self):
        self.check({"targets/sample/Sample.v": SAMPLE_HEADER +
                    "Theorem size_accepted : SampleContract.size sample_bytes. Proof. reflexivity. Qed.\n"})

    def test_cheating_proofs_are_rejected(self):
        for name, changes in CHEATS.items():
            with self.subTest(cheat=name), self.assertRaises(Rejected) as caught:
                self.check(changes)
            print(f"\n{name}: {caught.exception.args[0]}")


if __name__ == "__main__":
    unittest.main()
