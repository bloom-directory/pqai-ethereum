"""Route pull requests to a target replay or the full repository recheck."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

UNPROVEN = {
    "Admitted", "admit", "give_up", "Axiom", "Axioms",
    "Parameter", "Parameters", "Conjecture", "Conjectures",
}
ROCQ_TOKENS = re.compile(r'''\(\*|\*\)|"(?:[^"]|"")*"|[\w']+''')


def first_unproven_token(source):
    comment_depth = 0
    for match in ROCQ_TOKENS.finditer(source):
        token = match.group()
        if token == "(*":
            comment_depth += 1
        elif token == "*)" and comment_depth:
            comment_depth -= 1
        elif comment_depth == 0 and token in UNPROVEN:
            return token
    return None


def validate_scope(folder, changes):
    spec = str(folder / "SPEC.md")
    if spec not in changes:
        sys.exit(f"A scope submission must change {spec}.")
    config = folder / "verify.conf"
    if config.is_symlink() or not config.is_file():
        sys.exit(f"A scope submission must provide {config}.")
    scope_files = ("SPEC.md", "Contract.v", "target.toml", "verify.conf", "adapter.rs")
    allowed = {str(folder / name) for name in scope_files}
    for path in changes:
        if path not in allowed:
            sys.exit(f"A scope submission may only change {', '.join(scope_files)} in {folder}: {path}")


def preserve_scope(before, after):
    """A sibling may add providers, but must keep the existing proof and ABI bindings."""
    from accept import bound_artifacts

    def reject(item):
        sys.exit(f"Existing {item} changed. Use a maintenance PR to revise a registered scope.")

    for field in ("proof", "statement"):
        if before[field] != after[field]:
            reject(field)
    for contract in before["contracts"]:
        if contract not in after["contracts"]:
            reject(f"contract {contract['module']}")
    current = {entry["id"]: entry for entry in after["milestones"]}
    for entry in before["milestones"]:
        key = entry["id"]
        if key not in current:
            reject(key)
        for field in ("statement", "theorem", "requires", "export"):
            if entry.get(field, []) != current[key].get(field, []):
                reject(f"{key} {field}")
        if bound_artifacts(before, entry) != bound_artifacts(after, current[key]):
            reject(f"{key} ordered artifact bindings")


def check_existing_scope(folder, milestones):
    from accept import parse_target, read_target

    def base(filename):
        return subprocess.check_output(["git", "show", f"HEAD^1:{folder}/{filename}"], text=True)

    before = parse_target(base("verify.conf"), folder / "verify.conf")
    before["milestones"] = tomllib.loads(base("target.toml"))["milestones"]
    after = read_target(folder / "verify.conf")
    after["milestones"] = milestones
    preserve_scope(before, after)


def validate_proof_changes(folder, changes):
    # The acceptance check reads these from the base branch, so a proof
    # can't change what it's checked against.
    for protected in ("Contract.v", "target.toml", "verify.conf", "adapter.rs"):
        if str(folder / protected) in changes:
            sys.exit(f"A proof submission must not change {folder}/{protected}. Use a scope submission.")


def validate_maintenance(pull, target, changes):
    if target != "repository":
        sys.exit("Maintenance requires Target: repository.")
    # Pushing a branch in the base repository requires repository write access.
    head_repository = pull["head"]["repo"]
    if not head_repository or head_repository["id"] != pull["base"]["repo"]["id"]:
        sys.exit("Maintenance requires a branch in the base repository.")
    # Keep these paths in sync with recheck.yml.
    if not any(
        path.startswith((".github/", "proof/"))
        or path in {"ltp", "verify", "catalogue.json"}
        or (path.startswith("targets/") and Path(path).name in {"Contract.v", "target.toml", "verify.conf"})
        for path in changes
    ):
        sys.exit("Maintenance must touch a path covered by Recheck proofs.")


def validate_obligation(body, target):
    lines = re.findall(r"^Obligation:[ \t]*([^\r\n]*)", body, re.MULTILINE)
    if len(lines) != 1:
        sys.exit("Include exactly one Obligation: <target>.<milestone> line.")
    if not re.fullmatch(re.escape(target) + r"(?:\.[a-z0-9]+(?:-[a-z0-9]+)*)+", lines[0].strip()):
        sys.exit(f"Obligation: must name a milestone of {target}, such as {target}.<milestone>.")
    return lines[0].strip()


def validate_provenance(body, kind, draft):
    if draft or kind == "maintenance":
        return

    for field in ("Agent", "Model"):
        lines = re.findall(rf"^{field}:[ \t]*([^\r\n]*)", body, re.MULTILINE)
        value = lines[0].strip() if len(lines) == 1 else ""
        if not value or re.fullmatch(r"<.*>", value):
            choices = "an agent name or none" if field == "Agent" else "a model name, unknown, or none"
            sys.exit(f"Include exactly one {field}: line with {choices}.")


def main():
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    pull = event["pull_request"]
    body = pull["body"] or ""
    targets = re.findall(r"^Target:[ \t]*([^\r\n]*)", body, re.MULTILINE)
    kinds = re.findall(r"^Contribution:[ \t]*([^\r\n]*)", body, re.MULTILINE)
    if len(targets) != 1 or not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", targets[0].strip()):
        sys.exit("Include exactly one Target: <catalogue-id> line.")
    if len(kinds) != 1 or kinds[0].strip() not in {"proof", "scope", "maintenance"}:
        sys.exit("Include exactly one Contribution: proof, scope, or maintenance line.")

    target, kind = targets[0].strip(), kinds[0].strip()
    validate_provenance(body, kind, pull.get("draft", False))
    folder = Path("targets") / target
    changes = subprocess.check_output(
        ["git", "diff", "--no-renames", "--name-only", "-z", "HEAD^1", "HEAD"],
        text=True,
    ).split("\0")[:-1]
    if kind == "maintenance":
        validate_maintenance(pull, target, changes)
        print("Validated repository maintenance. See the Recheck proofs workflow for full replay.")
        return
    obligation = validate_obligation(body, target)
    if kind == "scope":
        base = json.loads(subprocess.check_output(["git", "show", "HEAD^1:catalogue.json"]))
        previous = {m["id"] for t in base["targets"] if t["id"] == target
                    for m in t["milestones"] if m["scope"] == "registered"}
        ready = {m["id"] for t in base["targets"] for m in t["milestones"] if m["scope"] == "ready"}
        if obligation not in ready:
            sys.exit(f"{obligation} is not open for scope registration on the base branch.")
    if kind == "scope" and "catalogue.json" in changes:
        # Only derived readiness may change across target boundaries.
        from catalogue import read_plan, refresh, ROOT
        from accept import load_config
        refresh(base, load_config(ROOT)["targets"])
        if base != read_plan():
            sys.exit("A scope may only refresh catalogue readiness. Change the plan separately.")
        changes.remove("catalogue.json")
    if not changes or not all(path.startswith(f"{folder}/") for path in changes):
        sys.exit(f"Only changes under {folder}/ belong in this target submission.")
    spec = folder / "SPEC.md"
    if not spec.is_file():
        sys.exit(f"Missing {spec}.")
    if kind == "scope":
        validate_scope(folder, changes)
        from accept import load_milestones
        milestones = load_milestones(Path.cwd(), target)
        registered = {m["id"] for m in milestones}
        if registered != previous | {obligation}:
            sys.exit(f"Register only the claimed scope {obligation} and keep existing milestones.")
        if previous:
            check_existing_scope(folder, milestones)
    else:
        if not any(folder.rglob("*.v")) or not any(
            path.suffix in {".wat", ".wasm"} for path in folder.rglob("*") if path.is_file()
        ):
            sys.exit("A proof submission must include Rocq and WAT or Wasm sources.")
        if not any(Path(path).suffix in {".v", ".wat", ".wasm"} for path in changes):
            sys.exit("A proof submission must change a Rocq, WAT, or Wasm file.")
        validate_proof_changes(folder, changes)
        for source in sorted(folder.rglob("*.v")):
            found = first_unproven_token(source.read_text())
            if found:
                sys.exit(f"{source} uses {found}. Proofs must be complete and add no axioms.")

    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
        print(f"target={target}\nkind={kind}\nobligation={obligation}", file=output)
    print(f"Validated {kind} submission for {target}.")


if __name__ == "__main__":
    main()
