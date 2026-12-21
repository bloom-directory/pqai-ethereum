"""Check a target's proof against its closed contract.

This is the trusted acceptance step. CI runs the copy of this script from the
base branch, with the base branch's verify.conf, allowlist and Contract.v
files. Only the proof sources and the .wat files come from the submission.

A target's milestones are listed in the base branch's
targets/<target>/target.toml. Each names a closed statement in the
target's contract and the theorem a proof gives for it. The target's
headline statement, `accepted`, must be the conjunction of the milestone
statements in that order.

For each target the script:

1. assembles the submission's .wat files with the pinned wasm-tools and
   records their SHA-256,
2. writes ArtifactBytes.v from those bytes itself,
3. compiles the base Contract.v files, and a generated Headline.v that
   requires the headline to be the conjunction of the milestones,
4. compiles the submission's .v files,
5. for each milestone whose theorem the proof defines, compiles a generated
   Accept<n>.v that requires the theorem to have exactly the type
   `<statement> <artifact bytes...>`, and prints its assumptions. A
   milestone without its theorem is open,
6. checks every assumption against the allowlist, using the Rocq checker's
   fully qualified names.

A checked milestone can be accepted independently. A defined theorem that
doesn't check rejects the submission.

Markers carry a random mark chosen for each run. Accept.v elaborates the
submission's theorem name, and a tactic there can print to stdout, so
lines without the mark are content. Rocq-Elpi, which the image includes,
can read files and run commands, and the driver holds the mark, so a
proof can't use Elpi or Hierarchy Builder, which runs on it, or declare an
ML module.
"""

import argparse
import fnmatch
import hashlib
import json
import os
import secrets
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
QUALIFIED = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
SAFE_CONTEXT = {
    "* Theory: Set is predicative",
    "* Theory: Rewrite rules are not allowed",
    "* Constants/Inductives relying on type-in-type: <none>",
    "* Constants/Inductives relying on unsafe (co)fixpoints: <none>",
    "* Inductives whose positivity is assumed: <none>",
}
MILESTONE_ID = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*(?:\.[a-z0-9]+(?:-[a-z0-9]+)*)+")
STAGES = {
    "build": "assembling the artifacts",
    "contracts": "compiling the base contracts",
    "headline": "checking that the headline statement is the conjunction of the milestones",
    "proof": "compiling the submitted proof",
    "accept": "checking that the milestone theorem has exactly the contract's type",
    "check": "running the Rocq checker",
}


class Rejected(Exception):
    pass


def records(text, where, fields):
    for number, line in enumerate(text.splitlines(), 1):
        words = line.split()
        if not words or words[0].startswith("#"):
            continue
        key, *values = words
        if key not in fields or len(values) != fields[key]:
            raise Rejected(f"{where}:{number}: invalid {key} record")
        yield key, values


def parse_toolchain(text, where=".github/verify.conf"):
    fields = {"namespace": IDENT, "wasm_tools": re.compile(r"[0-9]+\.[0-9]+\.[0-9]+"),
              "wasmcert_revision": re.compile(r"[0-9a-f]{40}")}
    config = {}
    for key, (value,) in records(text, where, dict.fromkeys(fields, 1)):
        if key in config or not fields[key].fullmatch(value):
            raise Rejected(f"{where}: invalid or repeated {key}")
        config[key] = value
    if missing := fields.keys() - config.keys():
        raise Rejected(f"{where}: missing {', '.join(sorted(missing))}")
    return config


def parse_target(text, where):
    fields = {"proof": 1, "statement": 1, "source": 1, "contract": 2, "artifact": 2}
    target = {"sources": [], "contracts": [], "artifacts": []}
    for key, values in records(text, where, fields):
        if key in {"proof", "statement"}:
            pattern = IDENT if key == "proof" else QUALIFIED
            if key in target or not pattern.fullmatch(values[0]):
                raise Rejected(f"{where}: invalid or repeated {key}")
            target[key] = values[0]
            continue
        path = values[-1]
        if (not re.fullmatch(r"[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*", path)
                or any(part in {".", ".."} for part in path.split("/"))):
            raise Rejected(f"{where}: expected a repository-relative path, got {path}")
        if key == "source":
            target["sources"].append(path)
            continue
        name = values[0]
        group, name_key, path_key = (("contracts", "module", "path") if key == "contract"
                                      else ("artifacts", "name", "wat"))
        if not IDENT.fullmatch(name) or any(item[name_key] == name for item in target[group]):
            raise Rejected(f"{where}: invalid or repeated {key} name {name}")
        target[group].append({name_key: name, path_key: path})
    if not all(target.get(key) for key in ("proof", "statement", "sources", "contracts", "artifacts")):
        raise Rejected(f"{where}: expected proof, statement, source, contract and artifact records")
    return target


def read_target(path):
    return parse_target(regular_file(path).read_text(), path)


def bound_artifacts(target, entry):
    available = {item["name"]: item for item in target["artifacts"]}
    names = entry.get("artifacts", list(available))
    if (not isinstance(names, list) or not names or
            not all(isinstance(n, str) and n in available for n in names) or len(set(names)) != len(names)):
        raise Rejected(f"{entry['id']}: invalid artifact list")
    return [available[n] for n in names]


def validate_workspace(root, targets):
    """Replay isolates targets, but rocq-web publishes them in one workspace."""
    bindings = {}

    def bind(kind, key, source):
        previous = bindings.setdefault((kind, key), source)
        if previous != source:
            raise Rejected(f"Conflicting {kind} {key}: {previous} and {source}")

    for name, target in targets.items():
        folder = Path("targets") / name
        owned = [a for a in target["artifacts"] if Path(a["wat"]).is_relative_to(folder)]
        if len(owned) != 1:
            raise Rejected(f"{name}: ABI v1 requires exactly one owned artifact under {folder}/")
        for artifact in target["artifacts"]:
            bind("artifact", artifact["name"], artifact["wat"])
            bind("artifact path", artifact["wat"], artifact["name"])
        for contract in target["contracts"]:
            bind("contract", contract["module"], contract["path"])
        # Reserve the entry module even before the first proof is submitted.
        entry = target["proof"] + ".v"
        paths = list(proof_paths(root, target))
        if not any(path.name == entry for path in paths):
            bind("proof", entry, folder / entry)
        for path in paths:
            bind("proof", path.name, path.relative_to(root))


def load_config(trusted, *, historical=False):
    path = trusted / ".github" / "verify.conf"
    config = parse_toolchain(regular_file(path).read_text(), path)
    config["targets"] = {}
    for path in sorted((trusted / "targets").glob("*/verify.conf")):
        name = path.parent.name
        if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", name):
            raise Rejected(f"{path}: invalid target ID {name}")
        target = read_target(path)
        target["milestones"] = load_milestones(trusted, name, historical=historical)
        config["targets"][name] = target
    validate_workspace(trusted, config["targets"])
    known = {entry["id"]: bound_artifacts(target, entry)
             for target in config["targets"].values() for entry in target["milestones"]}
    for name, target in config["targets"].items():
        for entry in target["milestones"]:
            bound = known[entry["id"]]
            if not any(Path(item["wat"]).is_relative_to(Path("targets") / name) for item in bound):
                raise Rejected(f"{entry['id']}: bind an artifact of this target")
            for required in entry["requires"]:
                if required not in known or required == entry["id"]:
                    raise Rejected(f"{name}/target.toml: {entry['id']} requires unknown milestone {required}")
                for artifact in known[required]:
                    if artifact not in bound:
                        raise Rejected(f"{entry['id']}: include {artifact['wat']} as {artifact['name']} for {required}")
    return config


def validate_metadata(entry, exports, where, *, historical):
    allowed = {"id", "statement", "theorem", "requires", "artifacts", "recommended", "title", "summary", "export"}
    if not isinstance(entry, dict) or set(entry) - allowed:
        raise Rejected(f"{where}: invalid milestone fields")
    if not isinstance(entry.get("recommended", False), bool) or any(
            not isinstance(entry.get(key, ""), str) for key in ("title", "summary")):
        raise Rejected(f"{where}: invalid title, summary or recommendation")
    export = entry.get("export")
    required = {"name", "abi", "inputs"}
    if not isinstance(export, dict) or not required <= export.keys() <= required | {"memory"}:
        raise Rejected(f"{where}: each milestone needs an export name, ABI and input count")
    if export["abi"] == "buffers" and ("memory" in export or not historical):
        memory = export.get("memory")
        if (not isinstance(memory, dict) or set(memory) != {"output", "scratch", "on_error"}
                or memory["output"] not in ("returned-length", "capacity")
                or memory["scratch"] not in ("preserve", "writable")
                or memory["on_error"] not in ("preserve", "within-buffers")):
            raise Rejected(f"{where}: declare output, scratch and error memory effects")
    elif "memory" in export:
        raise Rejected(f"{where}: scalar exports cannot declare memory effects")
    name = export["name"]
    if not isinstance(name, str) or not name.strip() or name in exports:
        raise Rejected(f"{where}: invalid or duplicate export {name}")
    exports.add(name)
    if export["abi"] not in ("i64", "buffers") or type(export["inputs"]) is not int or export["inputs"] < 0:
        raise Rejected(f"{where}: invalid export ABI or input count")


def load_milestones(trusted, name, *, historical=False):
    """The target's milestones from the base branch, in conjunction order."""
    path = trusted / "targets" / name / "target.toml"
    where = f"targets/{name}/target.toml"
    try:
        if historical and not path.exists():
            # Only the baseline for proof preservation may predate target.toml.
            milestones = json.loads(regular_file(path.with_name("milestones.json")).read_text())["milestones"]
        else:
            data = tomllib.loads(regular_file(path).read_text())
            if set(data) != {"schema", "milestones"} or type(data["schema"]) is not int or data["schema"] != 1:
                raise Rejected(f"{where}: expected schema = 1 and milestones")
            milestones = data["milestones"]
            exports = set()
            for entry in milestones:
                validate_metadata(entry, exports, where, historical=historical)
    except (OSError, ValueError, KeyError, TypeError) as error:
        raise Rejected(f"{where}: can't read the milestones: {error}")
    if not isinstance(milestones, list) or not milestones:
        raise Rejected(f"{where}: list at least one milestone")
    seen = set()
    for entry in milestones:
        if not isinstance(entry, dict):
            raise Rejected(f"{where}: each milestone must be an object")
        identifier = entry.get("id")
        if not isinstance(identifier, str) or not MILESTONE_ID.fullmatch(identifier) \
                or not identifier.startswith(name + "."):
            raise Rejected(f"{where}: bad milestone id {identifier!r}")
        for field in ("statement", "theorem"):
            if not isinstance(entry.get(field), str) or not IDENT.fullmatch(entry[field]):
                raise Rejected(f"{where}: bad {field} for {identifier}")
        # The headline is the conjunction of the milestones. A milestone that
        # used `accepted` itself would have to be renamed, along with its
        # proof, before a scope pull request could add a second one.
        if entry["statement"] == "accepted":
            raise Rejected(f"{where}: give {identifier} its own statement; "
                           "`accepted` is the conjunction of the milestones")
        requires = entry.setdefault("requires", [])
        if not isinstance(requires, list) or not all(isinstance(item, str) for item in requires):
            raise Rejected(f"{where}: requires must be a list of milestone ids for {identifier}")
        for key in ("id", "statement", "theorem"):
            if (key, entry[key]) in seen:
                raise Rejected(f"{where}: duplicate {key} {entry[key]}")
            seen.add((key, entry[key]))
    return milestones


def contract_module(target):
    """The module that defines the headline statement, such as Specs.RootContract."""
    return target["statement"].rsplit(".", 1)[0]


def milestone_statement(target, entry):
    return f"{contract_module(target)}.{entry['statement']}"


def load_allowlist(trusted):
    lines = (trusted / ".github" / "assumptions-allowlist.txt").read_text().splitlines()
    return [line.strip() for line in lines if line.strip() and not line.startswith("#")]


def regular_file(path):
    if path.is_symlink() or not path.is_file():
        raise Rejected(f"{path} must be a regular file")
    return path


def rocq_code(text):
    """The text with each Rocq comment, which can nest, and each string
    literal replaced by a space. As in Rocq, they keep the tokens on either
    side apart, and a string inside a comment can't end the comment.

    Rocq opens a comment or string only where a token starts. A proof's own
    notation can make (* or " part of a symbol, as in "x +(* y", so outside
    comments each must follow a space, the start of the file, or the end of
    another comment or string."""
    out, depth, i, in_string, start = [], 0, 0, False, 0
    while i < len(text):
        if in_string:
            if text[i] == '"':
                if text[i + 1:i + 2] == '"':  # "" is an escaped quote
                    i += 2
                    continue
                in_string = False
                start = i + 1
            i += 1
        elif text[i] == '"' or text.startswith("(*", i):
            if not depth:
                if i != start and not text[i - 1].isspace():
                    line = text.count("\n", 0, i) + 1
                    raise Rejected(f"line {line}: put a space before this (* or \" "
                                   "so a notation symbol can't hide it")
                out.append(" ")
            if text[i] == '"':
                in_string = True
                i += 1
            else:
                depth += 1
                i += 2
        elif depth and text.startswith("*)", i):
            depth -= 1
            i += 2
            start = i
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return "".join(out)


# A proof states only milestone theorems. A theorem about a headline,
# `accepted`, would break when a scope pull request adds a milestone, and
# only a change to the proof could fix it.
HEADLINE = re.compile(r"(?:(?<![\w'.])|(?<=\d))(?:[A-Za-z_][\w']*\s*\.)*accepted(?![\w'])")

# Code that reads files or runs commands could learn this run's mark.
# Hierarchy Builder's commands are Elpi programs, named HB.<command>.
# Rocq reads Nat .add as Nat.add and 1elpi as 1 elpi, and ident:{{ ... }}
# is a quotation, whose text it reads raw.
PLUGIN = re.compile(
    r"(?:(?<![\w'])|(?<=\d))"
    r"(?:(?i:elpi)|Declare\s+ML\s+Module|From\s+HB|HB(?=\s*\.[A-Za-z_]))(?![\w'])"
    r"|:\{\{")


def proof_paths(submission, target):
    for folder in target["sources"]:
        directory = submission / folder
        for path in sorted(directory.iterdir()):
            if path.suffix != ".v" or path.name in {"Contract.v", "ArtifactBytes.v"}:
                continue
            yield path


def proof_sources(submission, target):
    """The submission's .v files, by file name. Contract.v comes from the
    base branch and ArtifactBytes.v is written by this script."""
    sources = {}
    for path in proof_paths(submission, target):
        if not IDENT.fullmatch(path.stem):
            raise Rejected(f"{path}: Rocq file names must be identifiers")
        if path.name in sources:
            raise Rejected(f"{path}: another source folder has a file with this name")
        sources[path.name] = regular_file(path)
        try:
            code = rocq_code(path.read_text())
        except Rejected as error:
            raise Rejected(f"{path}: {error}") from None
        found = HEADLINE.search(code)
        if found:
            raise Rejected(f"{path}: mentions the headline {found.group(0)}; "
                           "prove each milestone's statement instead")
        found = PLUGIN.search(code)
        if found:
            raise Rejected(f"{path}: uses {found.group(0)}; a proof can't use Elpi, "
                           "Hierarchy Builder or ML modules")
    return sources


def artifact_arguments(config, target, entry):
    return " ".join(f"{config['namespace']}.ArtifactBytes.{item['name']}" for item in bound_artifacts(target, entry))


def scope_only(tree, name, target):
    """An initial scope has neither its own artifact inputs nor a proof module."""
    folder = Path("targets") / name
    artifacts = (Path(item["wat"]) for item in target["artifacts"])
    owned = [path for path in artifacts if path.is_relative_to(folder)]
    proofs = [Path(source) / f"{target['proof']}.v" for source in target["sources"]]
    return not any(os.path.lexists(tree / path) for path in owned + proofs)


def headline_file(target):
    """Requires the headline to be the conjunction of the milestone
    statements, in order, for all artifact bytes."""
    contracts = " ".join(item["module"] for item in target["contracts"])
    names = [f"b{index}" for index in range(len(target["artifacts"]))]
    binders = " ".join(f"({name} : list Byte.byte)" for name in names)
    applied = " ".join(names)
    variables = {item["name"]: var for item, var in zip(target["artifacts"], names)}

    def term(entry):
        args = " ".join(variables[item["name"]] for item in bound_artifacts(target, entry))
        return f"{milestone_statement(target, entry)} {args}"

    conjunction = " /\\ ".join(term(entry) for entry in target["milestones"])
    return f"""From Stdlib Require Import List Strings.Byte.
From Specs Require {contracts}.

Definition headline_is_conjunction :
  forall {binders}, {target['statement']} {applied} <-> ({conjunction}) :=
  fun {applied} => iff_refl _.
"""


def probe_file(config, target, entry):
    """Compiles only when the proof defines the milestone's theorem."""
    return f"""From {config['namespace']} Require {target['proof']}.
Check {config['namespace']}.{target['proof']}.{entry['theorem']}.
"""


def accept_file(config, target, entry):
    namespace = config["namespace"]
    contracts = " ".join(item["module"] for item in target["contracts"])
    theorem = f"{namespace}.{target['proof']}.{entry['theorem']}"
    statement = f"{milestone_statement(target, entry)} {artifact_arguments(config, target, entry)}"
    return f"""From Specs Require {contracts}.
From {namespace} Require ArtifactBytes {target['proof']}.

Goal True.
  let found := type of {theorem} in
  constr_eq found ({statement}).
  exact I.
Qed.

Definition accepted_proof : {statement} := {theorem}.
Print Assumptions accepted_proof.
"""


def milestone_driver(index, entry, mark):
    """Check one milestone, or report it open when the proof doesn't define
    its theorem. The probe's output is discarded, so only the generated
    Accept<n>.v and the Rocq checker write to stdout."""
    return f"""
printf '{mark} milestone %s\\n' {entry['id']}
if rocq compile -q "$@" trusted/Has{index}.v >/dev/null 2>&1; then
    printf '{mark} stage accept\\n'
    printf '{mark} assumptions-begin\\n'
    rocq compile -q "$@" trusted/Accept{index}.v
    printf '{mark} assumptions-end\\n'
    printf '{mark} stage check\\n'
    printf '{mark} context-begin\\n'
    rocqchk -silent -o "$@" Trusted.Accept{index} 2>&1
    printf '{mark} context-end\\n'
else
    printf '{mark} open %s\\n' {entry['id']}
fi"""


def driver(config, target, capture_wasm=False, *, mark, scope=False, staged=None):
    namespace = config["namespace"]
    milestones = "".join(milestone_driver(index, entry, mark) for index, entry in enumerate(target["milestones"]))
    contracts = "\n".join(
        f'rocq compile -q "$@" spec/{item["module"]}.v >&2' for item in target["contracts"]
    )
    check_contracts = f"""set -- -R "$theories" Wasm -Q spec Specs -Q proof {namespace} -Q trusted Trusted
printf '{mark} stage contracts\\n'
{contracts}

printf '{mark} stage headline\\n'
rocq compile -q "$@" trusted/Headline.v >&2
"""
    setup = """set -eu
cd "$(dirname "$0")"
: "${WASMCERT:?Set WASMCERT to the built WasmCert-Rocq checkout}"
theories="$WASMCERT/_build/default/theories"
"""
    if scope:
        open_milestones = "\n".join(
            f"printf '{mark} milestone %s\\n{mark} open %s\\n' {entry['id']} {entry['id']}"
            for entry in target["milestones"]
        )
        return f"{setup}{check_contracts}{open_milestones}\nprintf '{mark} stage done\\n'\n"
    if staged is None:
        staged = target["artifacts"]
    artifacts = "\n".join(
        f'wasm-tools parse wat/{item["name"]}.wat -o wasm/{item["name"]}.wasm\n'
        f'wasm-tools validate wasm/{item["name"]}.wasm\n'
        f'printf "{mark} sha256 %s %s\\n" {item["name"]} "$(digest wasm/{item["name"]}.wasm)"\n'
        f'embed wasm/{item["name"]}.wasm {item["name"]} >> proof/ArtifactBytes.v'
        for item in staged
    )
    export_wasm = "\n".join(
        f'printf "{mark} wasm %s %s\\n" {item["name"]} "$(od -An -v -tx1 wasm/{item["name"]}.wasm | tr -d \'[:space:]\')"'
        for item in staged
    ) if capture_wasm else ""
    return f"""{setup}. ./replay.sh

digest() {{
    if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1"; else shasum -a 256 "$1"; fi |
        cut -d' ' -f1
}}

printf '{mark} stage build\\n'
printf '{mark} wasm-tools %s\\n' "$(wasm-tools --version)"
printf '%s\\n' 'From Stdlib Require Import List Strings.Byte.' 'Import ListNotations.' \\
    > proof/ArtifactBytes.v
{artifacts}

{check_contracts}
printf '{mark} stage proof\\n'
compile_proof "$@" >&2
{milestones}
{export_wasm}
printf '{mark} stage done\\n'
"""


def prepare(work, config, name, trusted, submission, capture_wasm=False, *, mark, scope=False):
    target = config["targets"][name]
    for folder in ("spec", "proof", "trusted", "wat", "wasm"):
        (work / folder).mkdir()
    for item in target["contracts"]:
        shutil.copyfile(regular_file(trusted / item["path"]), work / "spec" / f"{item['module']}.v")
    (work / "trusted" / "Headline.v").write_text(headline_file(target))
    # Later scopes can bind a provider that has no implementation yet.
    # Keep the full headline and all probes. Never synthesize missing bytes.
    staged = [item for item in target["artifacts"]
              if Path(item["wat"]).is_relative_to(Path("targets") / name)
              or os.path.lexists(submission / item["wat"])]
    (work / "run.sh").write_text(driver(config, target, capture_wasm, mark=mark, scope=scope, staged=staged))
    if scope:
        # An upstream contract can be registered before its first artifact exists.
        return
    sources = proof_sources(submission, target)
    if f"{target['proof']}.v" not in sources:
        raise Rejected(f"Missing proof module {target['proof']}.v for {name}")
    for file_name, path in sources.items():
        shutil.copyfile(path, work / "proof" / file_name)
    for item in staged:
        shutil.copyfile(regular_file(submission / item["wat"]), work / "wat" / f"{item['name']}.wat")
    for index, entry in enumerate(target["milestones"]):
        (work / "trusted" / f"Has{index}.v").write_text(probe_file(config, target, entry))
        (work / "trusted" / f"Accept{index}.v").write_text(accept_file(config, target, entry))
    shutil.copyfile(Path(__file__).with_name("replay.sh"), work / "replay.sh")
    return staged


def run(work, image):
    if image:
        archive = subprocess.run(["tar", "-C", str(work), "-cf", "-", "."], check=True, stdout=subprocess.PIPE)
        command = [
            "docker", "run", "--rm", "-i", "--network", "none", "--cap-drop", "ALL",
            "--security-opt", "no-new-privileges", image, "sh", "-ec",
            'work=$(mktemp -d); tar -xf - -C "$work"; exec opam exec -- sh "$work/run.sh"',
        ]
        return subprocess.run(command, input=archive.stdout, stdout=subprocess.PIPE)
    return subprocess.run(["sh", str(work / "run.sh")], stdout=subprocess.PIPE)


def parse_output(text, mark):
    """Split the driver's stdout into its marked parts. Assumption and
    checker blocks belong to the milestone named before them. Lines without
    this run's mark are content, whatever they say."""
    result = {"stage": None, "wasm_tools": None, "sha256": [], "wasm": [], "milestones": {}}
    block = None
    current = None
    lines = []
    for line in text.splitlines():
        if line.startswith(mark + " "):
            marker = line[len(mark) + 1:]
            if marker.startswith("milestone "):
                current = {"open": False, "assumptions": None, "context": None}
                result["milestones"][marker[10:]] = current
            elif marker.startswith("open ") and current is not None:
                current["open"] = True
            elif marker in ("assumptions-begin", "context-begin"):
                block, lines = marker.split("-")[0], []
            elif marker in ("assumptions-end", "context-end"):
                if current is not None:
                    current[block] = lines
                block = None
            elif marker.startswith("stage "):
                result["stage"] = marker[6:]
            elif marker.startswith("wasm-tools "):
                result["wasm_tools"] = marker[11:]
            elif marker.startswith("sha256 "):
                result["sha256"].append(tuple(marker[7:].split(" ", 1)))
            elif marker.startswith("wasm "):
                result["wasm"].append(tuple(marker[5:].split(" ", 1)))
        elif block:
            lines.append(line)
    return result


def printed_assumptions(lines):
    """Names from Print Assumptions. Only axioms are acceptable."""
    names = []
    for line in lines:
        if not line or line[0].isspace() or line == "Closed under the global context":
            continue
        entry = re.match(r"([^\s:]+) :(?: |$)", line)
        if entry:
            names.append(entry.group(1))
        elif line != "Axioms:":
            raise Rejected(f"Print Assumptions reports more than axioms: {line}")
    return names


def checked_axioms(lines):
    """Fully qualified axioms from rocqchk -o. Every unsafe section must be empty."""
    axioms = []
    section = None
    for line in lines:
        stripped = line.strip()
        if not stripped or stripped in ("CONTEXT SUMMARY", "==============="):
            continue
        if line.startswith("* "):
            if line in ("* Axioms:", "* Axioms: <none>"):
                section = "axioms"
            elif line in SAFE_CONTEXT:
                section = None
            else:
                raise Rejected(f"The Rocq checker reports an unsafe context: {line}")
        elif section == "axioms" and QUALIFIED.fullmatch(stripped):
            axioms.append(stripped)
        else:
            raise Rejected(f"Unexpected Rocq checker output: {line}")
    return axioms


def check_assumptions(printed, checked, allowlist):
    """Resolve each printed name to the checker's full names. Every candidate
    must be allowlisted, so a local axiom can't hide behind a short name."""
    resolved = []
    for name in printed:
        candidates = [full for full in checked if full == name or full.endswith("." + name)]
        if not candidates:
            raise Rejected(f"Can't resolve assumption {name} to a checked axiom")
        for full in candidates:
            if not any(fnmatch.fnmatchcase(full, pattern) for pattern in allowlist):
                raise Rejected(f"Assumption {full} is not in .github/assumptions-allowlist.txt")
            resolved.append(full)
    return sorted(set(resolved))


def check_target(config, name, trusted, submission, image, any_wasm_tools, allowlist, capture_wasm=False,
                 *, allow_scope=False):
    target = config["targets"][name]
    scope = allow_scope and trusted == submission and scope_only(trusted, name, target)
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        mark = "@@" + secrets.token_hex(16)
        staged = prepare(work, config, name, trusted, submission, capture_wasm, mark=mark, scope=scope)
        process = run(work, image)
    report = parse_output(process.stdout.decode(errors="replace"), mark)
    expected = config["wasm_tools"]
    if report["wasm_tools"] and not any_wasm_tools and report["wasm_tools"].split(" ")[:2] != ["wasm-tools", expected]:
        raise Rejected(f"Expected wasm-tools {expected}, found {report['wasm_tools']}")
    if process.returncode != 0 or report["stage"] != "done":
        stage = STAGES.get(report["stage"], report["stage"] or "starting")
        current = list(report["milestones"])[-1:] if report["stage"] in ("accept", "check") else []
        raise Rejected(f"Failed while {stage}" + "".join(f" for {item}" for item in current), report)
    if list(report["milestones"]) != [entry["id"] for entry in target["milestones"]]:
        raise Rejected("Incomplete milestone output in replay", report)
    report["proved"], report["open"], axioms = [], [], set()
    for identifier, result in report["milestones"].items():
        if result["open"]:
            report["open"].append(identifier)
            continue
        try:
            printed = printed_assumptions(result["assumptions"])
            result["axioms"] = check_assumptions(printed, checked_axioms(result["context"]), allowlist)
        except Rejected as error:
            raise Rejected(f"{identifier}: {error.args[0]}", report)
        report["proved"].append(identifier)
        axioms.update(result["axioms"])
    report["axioms"] = sorted(axioms)
    report["staged"] = staged or []
    for entry in target["milestones"]:
        if entry["id"] in report["proved"]:
            for item in bound_artifacts(target, entry):
                if item not in report["staged"]:
                    raise Rejected(f"{entry['id']} lacks {item['wat']}")
    report["all_milestones_proved"] = not report["open"]
    report["scope_only"] = scope
    return report


def required_milestones(target, obligation, base_proved):
    """Preserve existing proofs and require the named milestone."""
    ids = [entry["id"] for entry in target["milestones"]]
    if obligation not in ids:
        raise Rejected(f"{obligation} is not a milestone in the base branch's target.toml. "
                       "Land its scope first.")
    return [identifier for identifier in ids if identifier == obligation or identifier in base_proved]


def check_required(report, required, *, claim=False):
    if claim and not report["proved"]:
        raise Rejected("A proof submission must prove at least one milestone", report)
    missing = [identifier for identifier in required if identifier not in report["proved"]]
    if missing:
        raise Rejected("Not proved: " + ", ".join(missing), report)


def check_dependencies(config, reports):
    proved = {key for report in reports.values() for key in report["proved"]}
    for name in reports:
        for entry in config["targets"][name]["milestones"]:
            if entry["id"] in proved:
                missing = set(entry["requires"]) - proved
                if missing:
                    raise Rejected(f"{entry['id']} lacks proved prerequisites: {sorted(missing)}")


def check_retirements(before, after, prior, proved):
    for old, successor in before.items():
        if after.get(old) != successor:
            raise Rejected(f"Cannot rewrite retirement of {old}")
    for old in after.keys() - before.keys():
        successor = after[old]
        if (old not in prior or old in proved or successor not in prior or successor not in proved
                or old.split(".")[0] != successor.split(".")[0]):
            raise Rejected(f"Invalid retirement: {old} -> {successor}")
    missing = prior - after.keys() - proved
    if missing:
        raise Rejected("Not proved: " + ", ".join(sorted(missing)))


def preserve_proofs(base, current, reports, image, any_wasm_tools):
    def retired(tree):
        return json.loads(regular_file(tree / "catalogue.json").read_text()).get("retired", {})

    prior_ids = set()
    previous = load_config(base, historical=True)
    allowlist = load_allowlist(base)
    for name, target in previous["targets"].items():
        if scope_only(base, name, target):
            continue
        prior = check_target(previous, name, base, base, image, any_wasm_tools, allowlist)
        prior_ids.update(prior["proved"])
    proved = {key for report in reports.values() for key in report["proved"]}
    check_retirements(retired(base), retired(current), prior_ids, proved)


def bundle_target(target, report):
    names = [item["name"] for item in report.get("staged", target["artifacts"])]
    if (not names or len(set(names)) != len(names)
            or [name for name, _ in report["sha256"]] != names
            or [name for name, _ in report["wasm"]] != names):
        raise Rejected("Incomplete or duplicate Wasm artifacts in replay output")
    artifacts = {}
    for (name, encoded), (_, digest) in zip(report["wasm"], report["sha256"]):
        try:
            wasm = bytes.fromhex(encoded)
        except ValueError as error:
            raise Rejected(f"Invalid Wasm encoding for {name}") from error
        if hashlib.sha256(wasm).hexdigest() != digest:
            raise Rejected(f"Checked bytes do not match the SHA-256 for {name}")
        artifacts[name] = wasm
    return artifacts


def write_bundle(destination, revision, image_id, config, reports):
    if not reports:
        raise Rejected("No checked targets to publish")
    destination.mkdir()
    manifest = {"schema_version": 2, "revision": revision, "checker_image_id": image_id, "targets": {}}
    for name, report in reports.items():
        target = config["targets"][name]
        folder = destination / name
        folder.mkdir()
        for artifact, wasm in report["checked_wasm"].items():
            (folder / f"{artifact}.wasm").write_bytes(wasm)
        manifest["targets"][name] = {
            "statement": target["statement"],
            "accepted": report["all_milestones_proved"],
            "milestones": [
                {"id": entry["id"],
                 "statement": milestone_statement(target, entry),
                 "theorem": f"{config['namespace']}.{target['proof']}.{entry['theorem']}",
                 "status": "proved" if entry["id"] in report["proved"] else "open",
                 "assumptions": report["milestones"][entry["id"]].get("axioms", []),
                 "artifacts": [a["name"] for a in bound_artifacts(target, entry)],
                 "requires": entry["requires"]}
                for entry in target["milestones"]
            ],
            "contracts": target["contracts"],
            "wasm_tools": report["wasm_tools"],
            "assumptions": report["axioms"],
            "artifacts": [
                {"name": item["name"], "source": item["wat"],
                 "file": f"{name}/{item['name']}.wasm", "sha256": digest}
                for item, (_, digest) in zip(report.get("staged", target["artifacts"]), report["sha256"])
            ],
        }
    (destination / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")


def summary(name, target, report, error=None):
    lines = [f"### Acceptance: {name}", ""]
    lines.append(f"Statement: `{target['statement']} ...`")
    if report and report.get("wasm_tools"):
        lines.append(f"Assembler: `{report['wasm_tools']}`")
    lines.append("")
    if report and report.get("sha256"):
        lines += ["| Artifact | SHA-256 |", "| --- | --- |"]
        lines += [f"| `{artifact}` | `{digest}` |" for artifact, digest in report["sha256"]]
        lines.append("")
    if report and "proved" in report:
        lines += ["| Milestone | Statement | Status |", "| --- | --- | --- |"]
        lines += [f"| `{entry['id']}` | `{milestone_statement(target, entry)}` | "
                  f"{'proved' if entry['id'] in report['proved'] else 'open'} |" for entry in target["milestones"]]
        lines.append("")
    if error:
        lines.append(f"**Rejected.** {error}")
    elif report.get("scope_only"):
        lines.append("**Scope checked.** The first proof submission will provide the implementation and proof.")
    elif report["all_milestones_proved"]:
        lines.append("**All registered milestones proved.** Assumptions: " + ", ".join(f"`{axiom}`" for axiom in report["axioms"]))
    else:
        lines.append("**Checked, open milestones remain.** Assumptions: "
                     + (", ".join(f"`{axiom}`" for axiom in report["axioms"]) or "none"))
    return "\n".join(lines) + "\n"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--trusted", type=Path, required=True, help="base-branch tree")
    parser.add_argument("--submission", type=Path, required=True, help="submission tree")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--target")
    group.add_argument("--all", action="store_true")
    group.add_argument("--list-replayable", action="store_true", help="list targets with implementation or proof inputs")
    parser.add_argument("--image", help="replay image; without it, run with local tools")
    parser.add_argument("--any-wasm-tools", action="store_true",
                        help="accept any wasm-tools version, for local tests")
    parser.add_argument("--preserve-from", type=Path, help="require all previously proved IDs on --all")
    parser.add_argument("--replay-bundle", type=Path,
                        help="export checked Wasm and a manifest to a new directory")
    parser.add_argument("--require", choices=["checked", "claim"], default="checked",
                        help="checked: every milestone the proof defines must check (default). "
                        "claim: require at least one checked milestone, the named milestone "
                        "and every milestone the trusted tree proves")
    parser.add_argument("--obligation", default="", help="the milestone a proof pull request claims")
    args = parser.parse_args(argv)
    if args.preserve_from and not args.all:
        parser.error("--preserve-from requires --all")
    if args.require == "claim" and args.all:
        parser.error("--require claim checks one --target")

    trusted, submission = args.trusted.resolve(), args.submission.resolve()
    config = load_config(trusted)
    if args.list_replayable:
        for name, target in config["targets"].items():
            if not scope_only(submission, name, target):
                print(name)
        return 0
    allowlist = load_allowlist(trusted)
    names = sorted(config["targets"]) if args.all else [args.target]
    reports = {}
    image = args.image
    if args.replay_bundle:
        if not args.all or trusted != submission or not args.image or args.any_wasm_tools:
            parser.error("--replay-bundle requires --all, one checkout and a pinned checker image")
        if any(not re.fullmatch(r"[a-z0-9][a-z0-9-]*", name) for name in names):
            parser.error("invalid target ID for a replay bundle")
        if subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=all"], cwd=trusted):
            parser.error("--replay-bundle requires a clean checkout")
        revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=trusted, text=True).strip()
        image = subprocess.check_output(
            ["docker", "image", "inspect", "--format", "{{.Id}}", image], text=True).strip()
    status = 0
    for name in names:
        if name not in config["targets"]:
            message = f"{name} has no verify.conf, so it can't be checked mechanically."
            print(f"::error::{message}")
            write_summary(f"### Acceptance: {name}\n\n**Rejected.** {message}\n")
            status = 1
            continue
        target = config["targets"][name]
        try:
            required = []
            if args.require == "claim":
                try:
                    base = check_target(config, name, trusted, trusted, image, args.any_wasm_tools, allowlist,
                                        allow_scope=True)
                except Rejected as error:
                    raise Rejected(f"The base branch doesn't check: {error.args[0]}")
                print(f"{name}: base branch proves " + (", ".join(base["proved"]) or "no milestones"))
                required = required_milestones(target, args.obligation.strip(), base["proved"])
            report = check_target(config, name, trusted, submission, image, args.any_wasm_tools, allowlist,
                                  capture_wasm=bool(args.replay_bundle), allow_scope=args.all)
            check_required(report, required, claim=args.require == "claim")
            if args.replay_bundle:
                report["checked_wasm"] = {} if report["scope_only"] else bundle_target(target, report)
            reports[name] = report
        except Rejected as error:
            report = error.args[1] if len(error.args) > 1 else None
            print(f"::error::{name}: {error.args[0]}")
            write_summary(summary(name, target, report, error.args[0]))
            status = 1
            continue
        for artifact, digest in report["sha256"]:
            print(f"{name}: {artifact} sha256 {digest}")
        for identifier in report["proved"]:
            print(f"{name}: {identifier} proved with " + ", ".join(report["milestones"][identifier]["axioms"]))
        for identifier in report["open"]:
            print(f"::notice::{name}: {identifier} is open")
        print(f"{name}: {len(report['proved'])}/{len(target['milestones'])} milestones proved")
        write_summary(summary(name, target, report))
    if not status:
        try:
            # A single-target check also needs proof evidence from its providers.
            pending = list(reports)
            while pending:
                name = pending.pop()
                for entry in config["targets"][name]["milestones"]:
                    if entry["id"] not in reports[name]["proved"]:
                        continue
                    for required in entry["requires"]:
                        provider = required.split(".")[0]
                        if provider not in reports:
                            reports[provider] = check_target(config, provider, trusted, submission,
                                                             image, args.any_wasm_tools, allowlist)
                            pending.append(provider)
            check_dependencies(config, reports)
            if args.preserve_from:
                preserve_proofs(args.preserve_from.resolve(), trusted, reports, image, args.any_wasm_tools)
        except Rejected as error:
            print(f"::error::{error.args[0]}")
            return 1
    if args.replay_bundle and not status:
        write_bundle(args.replay_bundle, revision, image, config, reports)
    return status


def write_summary(text):
    path = os.environ.get("GITHUB_STEP_SUMMARY")
    if path:
        with open(path, "a") as handle:
            handle.write(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    sys.exit(main())
