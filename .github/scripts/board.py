"""Read registered scopes from this checkout. Only replay can earn proof credit."""
import json
from pathlib import Path
import re
import subprocess
import sys

from accept import load_config

ROOT = Path(__file__).resolve().parents[2]


def output(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True)


def hosted(repo):
    # Read the check emitted by recheck.yml for the exact main revision.
    revision = output("gh", "api", f"repos/{repo}/commits/main", "--jq", ".sha").strip()
    checks = json.loads(output("gh", "api", f"repos/{repo}/commits/{revision}/check-runs",
                               "-X", "GET", "-f", "check_name=Milestone replay"))
    proved = set()
    for check in checks["check_runs"]:
        if check["app"]["slug"] == "github-actions" and check["conclusion"] == "success":
            report = json.loads(check["output"]["summary"])
            if report["revision"] == revision:
                proved.update(report["proved"])
    pages = json.loads(output("gh", "api", "--paginate", "--slurp",
                              f"repos/{repo}/pulls?state=open&per_page=100"))
    return proved, [pull for page in pages for pull in page]


def local():
    branches = output("git", "for-each-ref", "--format=%(refname:strip=3)", "refs/heads/claim/")
    pulls = []
    for task in branches.splitlines():
        target = task.split(".")[0]
        body = f"Target: {target}"
        if "." in task:
            body += f"\nObligation: {task}"
        pulls.append(dict(state="open", body=body, number="local", user=dict(login="local")))
    return set(), pulls


def board(targets, proved, pulls):
    claims = {}
    for pull in pulls:
        body = pull.get("body") or ""
        match = re.search(r"^Target:[ \t]*([a-z0-9-]+)[ \t]*\r?$", body, re.M)
        if not match or pull.get("state") != "open":
            continue
        target = match[1]
        ids = re.findall(r"^Obligation:[ \t]*([a-z0-9.-]+)[ \t]*\r?$", body, re.M)
        tag = f"#{pull['number']}"
        if any(label["name"] == "claim-expired" for label in pull.get("labels", [])):
            tag += ":expired"
        if pull.get("draft"):
            tag += ":draft"
        if len(ids) == 1 and ids[0].startswith(target + "."):
            tag += "+" + ids[0]
        claims.setdefault(target, []).append(tag + "@" + pull["user"]["login"])
    for name, target in targets.items():
        entries = target["milestones"]
        ready, listed = [], []
        for item in sorted(entries, key=lambda e: not e.get("recommended")):
            key = item["id"]
            status = "proved" if key in proved else "blocked" if set(item["requires"]) - proved else "open"
            if status == "open":
                ready.append(key)
            listed.append(f"{key}:{status}:1")
        print(name, ",".join(claims.get(name, [])) or "-",
              ",".join(ready) or "-", ",".join(listed))


if __name__ == "__main__":
    board(load_config(ROOT)["targets"], *(hosted(sys.argv[1]) if len(sys.argv) > 1 else local()))
