"""Independent inputs for checker, catalogue and lease regression tests."""
import json
from pathlib import Path
import shutil


def plan():
    def target(name, *items):
        return dict(id=name, title=name, rust=["fixture.rs"], lean=["Fixture.lean"], milestones=[
            dict(id=f"{name}.{key}", requires=deps, symbols=["sample"], acceptance="result", tests="cases")
            for key, deps in items
        ])

    repo = "https://github.com/leanEthereum/leanVM"
    sha = "a" * 40
    return dict(schemaVersion=1, stream="A",
                upstream=dict(repository=repo, commit=sha, url=f"{repo}/tree/{sha}"),
                targets=[target("sample", ("size", []), ("header", ["sample.size"])),
                         target("other", ("read", [])),
                         target("verifier", ("execution", ["sample.header", "other.read"]))])


def write_tree(root):
    source = Path(__file__).resolve().parents[2]
    (root / ".github").mkdir(parents=True)
    shutil.copy(source / ".github/verify.conf", root / ".github")
    (root / "catalogue.json").write_text(json.dumps(plan()))
    folder = root / "targets/sample"
    folder.mkdir(parents=True)
    (folder / "verify.conf").write_text(
        "proof Sample\nstatement Specs.SampleContract.accepted\nsource targets/sample\n"
        "contract SampleContract targets/sample/Contract.v\nartifact sample_bytes targets/sample/sample.wat\n")
    write_manifest(folder, [
        dict(id="sample.size", statement="size", theorem="size_accepted", requires=[])])
    (folder / "Contract.v").write_text(
        "From Stdlib Require Import List Strings.Byte.\n"
        "Definition size (bytes : list Byte.byte) := List.length bytes = 8.\n"
        "Definition accepted := size.\n")
    return folder


def write_manifest(folder, entries):
    lines = ["schema = 1"]
    for index, entry in enumerate(entries):
        lines.append("[[milestones]]")
        lines.extend(f"{key} = {json.dumps(value)}" for key, value in entry.items())
        lines.append(f'export = {{name = "op{index}", abi = "i64", inputs = 0}}')
    (folder / "target.toml").write_text("\n".join(lines) + "\n")
