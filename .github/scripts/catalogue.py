"""Check the Stream A plan offline or audit it against an exact leanVM checkout."""
import argparse
from graphlib import TopologicalSorter
import json
from pathlib import Path
import re
import subprocess

from accept import load_config, MILESTONE_ID

ROOT = Path(__file__).resolve().parents[2]
PLAN = ROOT / "catalogue.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_plan():
    return json.loads(PLAN.read_text())


def refresh(plan, registry):
    """Derive readiness from contracts, never from PRs or claimed proof results."""
    upstream = plan["upstream"]
    sha = upstream["commit"]
    require(plan["schemaVersion"] == 1 and plan["stream"] == "A", "Unknown catalogue")
    require(upstream["repository"] == "https://github.com/leanEthereum/leanVM" and
            re.fullmatch("[a-f0-9]{40}", sha) and
            upstream["url"] == f"https://github.com/leanEthereum/leanVM/tree/{sha}", "Invalid pin")
    registered = {m["id"]: m["requires"] for t in registry.values() for m in t["milestones"]}
    graph, targets = {}, {}
    for target in plan["targets"]:
        name = target["id"]
        require(re.fullmatch("[a-z0-9]+(-[a-z0-9]+)*", name) and name not in targets, name)
        require(all(target[k] for k in ("title", "rust", "lean", "milestones")), name)
        deps = set()
        for m in target["milestones"]:
            key = m["id"]
            require(key.startswith(name + ".") and MILESTONE_ID.fullmatch(key) and key not in graph, key)
            require(all(m[k] for k in ("symbols", "acceptance", "tests")), key)
            req = m["requires"]
            require(isinstance(req, list) and len(req) == len(set(req)), f"Invalid prerequisites: {key}")
            graph[key] = req
            deps.update(r.split(".")[0] for r in req)
            if key in registered:
                require(req == registered[key], f"Registry prerequisites differ for {key}")
                m["scope"] = "registered"
            else:
                m["scope"] = "ready" if set(req) <= registered.keys() else "waiting"
        targets[name] = target["requires"] = sorted(deps - {name})
    missing = (set(registered) | {r for req in graph.values() for r in req}) - graph.keys()
    require(not missing, f"Unknown milestones: {missing}")
    retired = plan.get("retired", {})
    require(isinstance(retired, dict), "Expected a retirement map")
    for old, successor in retired.items():
        require(MILESTONE_ID.fullmatch(old) and old not in graph and
                successor in (graph.keys() | retired.keys()) and
                old.split(".")[0] == successor.split(".")[0], f"Invalid retirement: {old}")
    history = {old: [new] for old, new in retired.items()}
    for edges in (graph, targets, history):
        tuple(TopologicalSorter(edges).static_order())
    # Every required component must feed the final checked entry point.
    seen, todo = set(), ["verifier.execution"]
    while todo:
        node = todo.pop()
        if node not in seen:
            seen.add(node)
            todo.extend(graph[node])
    require(seen == graph.keys(), f"Disconnected milestones: {graph.keys() - seen}")


def audit(plan, checkout):
    def git(*args):
        return subprocess.check_output(["git", "-C", checkout, *args], text=True).strip()

    sha = plan["upstream"]["commit"]
    require(git("rev-parse", "HEAD") == sha, "Checkout differs from catalogue pin")
    sources = {}
    for target in plan["targets"]:
        for path in target["rust"] + target["lean"]:
            if path not in sources:
                sources[path] = git("show", f"{sha}:{path}")
        rust = "\n".join(sources[p].split("#[cfg(test)]")[0] for p in target["rust"])
        for m in target["milestones"]:
            for symbol in m["symbols"]:
                require(re.search(r"\b(?:fn|struct|enum|const|type)\s+" + re.escape(symbol) + r"\b", rust), f"{m['id']}: {symbol}")
    files = git("ls-tree", "-r", "--name-only", sha, "crates/verifier/src").splitlines()
    extras = set(files) - sources.keys()
    require(extras == {"crates/verifier/src/da.rs"} and "da.rs" in plan["boundary"]["excluded"],
            f"Review verifier source coverage: {extras}")
    for field in ("entrypoint", "preparation", "lean"):
        path, symbol = plan["upstream"][field].split("#")
        require(symbol.split("::")[-1] in sources[path], f"Missing {field}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh", action="store_true", help="write derived dependencies and scope states")
    parser.add_argument("--upstream", type=Path, help="local leanVM checkout at the catalogue commit")
    args = parser.parse_args()
    plan = read_plan()
    refresh(plan, load_config(ROOT)["targets"])
    if args.upstream:
        audit(plan, args.upstream)
    if args.refresh:
        PLAN.write_text(json.dumps(plan, indent=2, ensure_ascii=False) + "\n")
    else:
        require(plan == read_plan(), "Stale catalogue. Run catalogue.py --refresh")
    print(f"{len(plan['targets'])} targets, {sum(len(t['milestones']) for t in plan['targets'])} milestones")


if __name__ == "__main__":
    main()
