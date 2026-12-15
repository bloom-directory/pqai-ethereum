"""Read registered scopes from this checkout. Only replay can earn proof credit."""
import json
from pathlib import Path
import subprocess
import sys

from accept import load_config
from claims import EXPIRED, CONFLICT, labels, reservation, owners
from catalogue import read_plan, refresh

ROOT = Path(__file__).resolve().parents[2]


def output(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True)


def hosted(repo, *, allow_pending=False):
    # Read the check emitted by recheck.yml for the exact main revision.
    revision = output("gh", "api", f"repos/{repo}/commits/main", "--jq", ".sha").strip()
    if output("git", "rev-parse", "HEAD").strip() != revision or output(
            "git", "status", "--porcelain", "--", "catalogue.json", "targets", ".github/verify.conf"):
        sys.exit("Use a clean catalogue and targets at upstream main before discovering or claiming work.")
    checks = json.loads(output("gh", "api", f"repos/{repo}/commits/{revision}/check-runs",
                               "-X", "GET", "-f", "check_name=Milestone replay"))
    proved = None
    for check in checks["check_runs"]:
        if (check["app"] or {}).get("slug") == "github-actions" and check["conclusion"] == "success":
            report = json.loads(check["output"]["summary"])
            if (report.get("revision") == revision and isinstance(report.get("proved"), list)
                    and all(isinstance(key, str) for key in report["proved"])):
                proved = set(report["proved"])
                break
    if proved is None and allow_pending:
        return None, []
    if proved is None:
        sys.exit(f"No successful Milestone replay for {revision}. Check Recheck proofs and retry.")
    pages = json.loads(output("gh", "api", "--paginate", "--slurp",
                              f"repos/{repo}/pulls?state=open&base=main&per_page=100"))
    return proved, [pull for page in pages for pull in page]


def local():
    branches = output("git", "for-each-ref", "--format=%(refname:strip=3)", "refs/heads/claim/")
    pulls = [dict(number="local", key=task, user=dict(login="local"))
             for task in branches.splitlines() if "." in task]
    return set(), pulls


def board(targets, proved, pulls, scopes=False):
    registered_ids = {m["id"] for t in targets.values() for m in t["milestones"]}
    claims = {}
    winners = owners(pulls)
    for pull in pulls:
        local_claim = pull["number"] == "local"
        if local_claim:
            key = pull["key"]
        else:
            task = reservation(pull)
            if not task or CONFLICT in labels(pull):
                continue
            kind, key = task
            if (kind == "proof") != (key in registered_ids):
                continue
            if EXPIRED not in labels(pull) and winners.get(task) != pull:
                continue
        tag = f"#{pull['number']}"
        if EXPIRED in labels(pull):
            tag += ":expired"
        target = key.split(".")[0]
        claims.setdefault(target, []).append(f"{tag}+{key}@{pull['user']['login']}")
    plan = read_plan()
    refresh(plan, targets)
    for target in plan["targets"]:
        name = target["id"]
        ready, listed = [], []
        for item in target["milestones"]:
            key = item["id"]
            registered = item["scope"] == "registered"
            if registered:
                status = "proved" if key in proved else "blocked" if set(item["requires"]) - proved else "open"
            else:
                status = "scope" if item["scope"] == "ready" else "blocked"
            if status == ("scope" if scopes else "open"):
                ready.append(key)
            listed.append(f"{key}:{status}:{int(registered)}")
        print(name, ",".join(claims.get(name, [])) or "-",
              ",".join(ready) or "-", ",".join(listed))


if __name__ == "__main__":
    args = sys.argv[1:]
    repo = next((arg for arg in args if arg != "--scope"), None)
    board(load_config(ROOT)["targets"], *(hosted(repo) if repo else local()), scopes="--scope" in args)
