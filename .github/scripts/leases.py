"""Reconcile open claims from trusted main. Never check out a contributor branch."""
from datetime import datetime, timedelta, timezone
import json
import os
import subprocess
from urllib.parse import quote

from board import hosted
from catalogue import read_plan
from claims import CONFLICT, EXPIRED, api, confirmation, labels, owners, reservation

LEASE = timedelta(days=2)


def when(timestamp):
    return datetime.fromisoformat(timestamp.replace("Z", "+00:00"))


def idle(repo, pull, cutoff):
    if not pull["draft"] or when(pull["created_at"]) > cutoff:
        return False
    number, author = pull["number"], pull["user"]["login"]
    def pages(path):
        data = api(repo, path + "?per_page=100", "--paginate", "--slurp")
        return (row for page in json.loads(data) for row in page)
    # Only the claimant renews a claim. Someone asking whether it is still
    # active, or offering to take it over, must not keep it active.
    for comment in pages(f"issues/{number}/comments"):
        if comment["user"]["login"] == author and cutoff < when(comment["created_at"]) <= cutoff + LEASE:
            return False
    # The run exists even if concurrency coalesced its pending job. A rerun
    # retains created_at. Never use contributor-controlled Git timestamps.
    since = quote(">" + cutoff.strftime("%Y-%m-%dT%H:%M:%SZ"), safe="")
    path = ("actions/workflows/leases.yml/runs?event=pull_request_target"
            f"&actor={quote(author, safe='')}&created={since}&per_page=100")
    runs = json.loads(api(repo, path, "--paginate", "--slurp"))
    for page in runs:
        for run in page["workflow_runs"]:
            if (run["display_title"] == f"Claim leases synchronize #{number}"
                    and run["actor"]["login"] == author
                    and cutoff < when(run["created_at"]) <= cutoff + LEASE):
                return False
    if runs and runs[0]["total_count"] > sum(len(page["workflow_runs"]) for page in runs):
        raise RuntimeError(f"Incomplete GitHub activity for #{number}, retry before expiring")
    return True


def change(repo, pull, label, add=True):
    path = f"issues/{pull['number']}/labels"
    if add:
        color = "B60205" if label in (EXPIRED, CONFLICT) else "007C67"
        subprocess.run(["gh", "label", "create", label, "--repo", repo, "--color", color,
                        "--force"], check=True)
        api(repo, path, "-f", f"labels[]={label}")
        pull["labels"].append({"name": label})
    else:
        api(repo, f"{path}/{quote(label, safe='')}", "-X", "DELETE")
        pull["labels"] = [item for item in pull["labels"] if item["name"] != label]


def release_closed(repo, marker):
    # A closed PR keeps its labels. Clear them before confirming a successor,
    # or reopening the old PR would restore its claim.
    path = f"issues?state=closed&labels={quote(marker, safe='')}&per_page=100"
    for page in json.loads(api(repo, path, "--paginate", "--slurp")):
        for issue in page:
            if "pull_request" in issue and issue["pull_request"].get("merged_at") is None:
                change(repo, issue, marker, False)


def available(plan, proved):
    for target in plan["targets"]:
        for m in target["milestones"]:
            if m["scope"] == "ready":
                yield "scope", m["id"]
            elif (m["scope"] == "registered" and m["id"] not in proved
                  and set(m["requires"]) <= proved):
                yield "proof", m["id"]


def reconcile(repo, pulls, ready, now):
    # GitHub can coalesce pending runs. Recompute all claims, never just the
    # event's PR. A losing PR cannot silently take over after a winner closes.
    candidates = []
    renewals = []
    for pull in pulls:
        task = reservation(pull)
        current = labels(pull)
        valid = task in ready and CONFLICT not in current
        for name in current:
            if name.startswith("claim:") and (not valid or name != confirmation(task)):
                change(repo, pull, name, False)
        if not valid:
            continue
        if idle(repo, pull, now - LEASE):
            if EXPIRED not in current:
                change(repo, pull, EXPIRED)
                fresh = json.loads(api(repo, f"pulls/{pull['number']}"))
                if fresh["state"] != "open" or reservation(fresh) != task:
                    continue
                if not idle(repo, fresh, now - LEASE):
                    change(repo, pull, EXPIRED, False)
                else:
                    api(repo, f"issues/{pull['number']}/comments", "-f",
                        "body=This draft expired after two idle days. Check ./ltp next before renewing.")
            if EXPIRED in labels(pull):
                if confirmation(task) in labels(pull):
                    change(repo, pull, confirmation(task), False)
                continue
        if EXPIRED in labels(pull):
            renewals.append(pull)
        else:
            candidates.append(pull)

    winners = owners(candidates)
    for pull in sorted(renewals, key=lambda p: p["number"]):
        task = reservation(pull)
        if task not in winners:
            change(repo, pull, EXPIRED, False)
            winners[task] = pull
        candidates.append(pull)

    for pull in candidates:
        task = reservation(pull)
        winner = winners[task]
        marker = confirmation(task)
        if winner != pull:
            change(repo, pull, CONFLICT)
            if marker in labels(pull):
                change(repo, pull, marker, False)
            api(repo, f"issues/{pull['number']}/comments", "-f",
                f"body={task[1]} belongs to #{winner['number']}. Close this PR and run ./ltp next.")
        elif marker not in labels(pull):
            release_closed(repo, marker)
            change(repo, pull, marker)


def sync(repo):
    proved, pulls = hosted(repo, allow_pending=True)
    if proved is None:
        print("Waiting for the new main revision's Milestone replay. Retry on the next reconciliation.")
        return
    reconcile(repo, pulls, set(available(read_plan(), proved)), datetime.now(timezone.utc))


if __name__ == "__main__":
    sync(os.environ["GH_REPO"])
