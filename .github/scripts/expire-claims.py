"""Label draft proof claims that have been idle for LEASE_DAYS days.

A claim is a draft pull request with a Contribution: proof or scope line.
With an Obligation: line it claims that milestone, otherwise the target. Activity is
the newest of: the pull request's creation, any commit's committer date, and
any comment by the pull request's author. Prints the numbers it labels. With
--dry-run it only prints them.
"""

import json
import os
import re
import subprocess
import sys
from datetime import datetime, timedelta, timezone

LABEL = os.environ.get("LABEL", "claim-expired")
DAYS = int(os.environ.get("LEASE_DAYS", "7"))
REPO = os.environ.get("GH_REPO", "bloom-directory/pqai-ethereum")
MESSAGE = (
    f"This draft has had no commits or comments from its author for {DAYS} days, so its claim "
    f"has expired (label `{LABEL}`). Anyone may now claim the target, or the "
    "milestone named in its Obligation: line, with `./ltp claim`. Push a "
    "commit or comment to renew only if nobody has taken over. To hand off, record the "
    "branch, SHA, progress, commands, blocker, next step and credits, then close this draft."
)


def gh(*args):
    return subprocess.run(["gh", *args, "--repo", REPO], check=True,
                          capture_output=True, text=True).stdout


def when(stamp):
    return datetime.fromisoformat(stamp.replace("Z", "+00:00"))


# Only the claimant renews a claim. A comment asking whether the claim is
# still active must not keep it active.
def by_author(comment, pull):
    login = (pull.get("author") or {}).get("login")
    return bool(login) and (comment.get("author") or {}).get("login") == login


def is_idle(pull, cutoff):
    if not re.search(r"^Contribution:[ \t]*(?:proof|scope)[ \t]*\r?$", pull.get("body") or "", re.M):
        return False
    stamps = [when(pull["createdAt"])]
    stamps += [when(commit["committedDate"]) for commit in pull["commits"]]
    stamps += [when(comment["createdAt"]) for comment in pull["comments"] if by_author(comment, pull)]
    return max(stamps) < cutoff


def has_expiry_label(pull):
    return any(label["name"] == LABEL for label in pull["labels"])


def claim(number):
    fields = "state,isDraft,body,createdAt,author,labels,commits,comments"
    return json.loads(gh("pr", "view", str(number), "--json", fields))


def is_idle_draft(pull, cutoff):
    return pull["state"] == "OPEN" and pull["isDraft"] and is_idle(pull, cutoff)


def expire_claims(now, dry):
    cutoff = now - timedelta(days=DAYS)
    pulls = json.loads(gh("pr", "list", "--state", "open", "--draft", "--limit", "500",
                          "--json", "number,createdAt,labels"))
    for pull in pulls:
        if when(pull["createdAt"]) >= cutoff or has_expiry_label(pull):
            continue
        number = str(pull["number"])
        current = claim(number)
        if not is_idle_draft(current, cutoff) or has_expiry_label(current):
            continue
        if not dry:
            gh("pr", "edit", number, "--add-label", LABEL)
            # Re-read after adding the label. A comment or push can land
            # between the previous check and the label write.
            current = claim(number)
            if not is_idle_draft(current, cutoff):
                if has_expiry_label(current):
                    gh("pr", "edit", number, "--remove-label", LABEL)
                continue
            if not has_expiry_label(current):
                continue
            gh("pr", "comment", number, "--body", MESSAGE)
        yield int(number)


def main():
    for number in expire_claims(datetime.now(timezone.utc), "--dry-run" in sys.argv[1:]):
        print(number)


if __name__ == "__main__":
    main()
