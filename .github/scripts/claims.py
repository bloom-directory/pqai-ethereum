"""Shared milestone reservations for discovery, the CLI and trusted CI."""
import json
import re
import subprocess
import sys
import time

EXPIRED = "claim-expired"
CONFLICT = "claim-conflict"


def field(body, name):
    values = re.findall(rf"^{name}:[ \t]*([^\r\n]*)", body, re.M)
    return values[0].strip() if len(values) == 1 else ""


def reservation(pull):
    body = pull.get("body") or ""
    target = field(body, "Target")
    kind = field(body, "Contribution")
    key = field(body, "Obligation")
    if (pull.get("state") == "open" and pull.get("base", {}).get("ref") == "main"
            and kind in ("proof", "scope") and re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", target)
            and re.fullmatch(re.escape(target) + r"(?:\.[a-z0-9]+(?:-[a-z0-9]+)*)+", key)):
        return kind, key


def labels(pull):
    return {label["name"] for label in pull.get("labels", [])}


def confirmation(task):
    return "claim:" + ":".join(task)


def priority(pull, task):
    # leases.py clears confirmations on closed PRs before granting a new one.
    # If two remain, prefer the later PR.
    if confirmation(task) in labels(pull):
        return 0, -pull["number"]
    return 1, pull["number"]


def owners(pulls):
    # A confirmed incumbent survives edits/reopens of older competing PRs.
    # GitHub assigns increasing PR numbers even for same-second arrivals.
    winners = {}
    for pull in pulls:
        task = reservation(pull)
        if not task or labels(pull) & {EXPIRED, CONFLICT}:
            continue
        if task not in winners or priority(pull, task) < priority(winners[task], task):
            winners[task] = pull
    return winners


def api(repo, path, *args):
    return subprocess.check_output(["gh", "api", f"repos/{repo}/{path}", *args], text=True)


def open_pulls(repo):
    pages = json.loads(api(repo, "pulls?state=open&base=main&per_page=100", "--paginate", "--slurp"))
    return [pull for page in pages for pull in page]


def require_owner(repo, number, expected=None, attempts=1):
    for attempt in range(attempts):
        if attempt:
            time.sleep(5)
        pulls = open_pulls(repo)
        pull = next((p for p in pulls if p["number"] == number), None)
        if pull is None:
            continue
        task = reservation(pull)
        if not task or (expected and expected != task):
            sys.exit(f"PR #{number} needs exactly one matching milestone claim.")
        winner = owners(pulls).get(task)
        if winner and winner != pull:
            sys.exit(f"{task[1]} belongs to #{winner['number']}. Close #{number} and run ./ltp next.")
        if labels(pull) & {EXPIRED, CONFLICT}:
            sys.exit(f"PR #{number} has expired or conflicts. Check ./ltp next before continuing.")
        if winner and confirmation(task) in labels(pull):
            return task
    sys.exit(f"No confirmed claim for #{number}. After main replay, retry ./ltp confirm on the claim branch.")


if __name__ == "__main__":
    repo, number, *args = sys.argv[1:]
    if args == ["--confirm"]:
        kind, key = require_owner(repo, int(number), attempts=37)
        print(f"Confirmed {kind} claim for {key} on #{number}.")
    else:
        kind, key, *flags = args
        require_owner(repo, int(number), (kind, key), 37 if "--wait" in flags else 1)
