"""Post one share card per credited proof PR, from trusted main only."""
import datetime as dt
import json
import os
import re
import subprocess
import time
import urllib.parse
import urllib.request

SITE = "https://pqai-ethereum.org"
REPO = "bloom-directory/pqai-ethereum"
MARKER = "<!-- pqai-contribution-card -->"


def timestamp(value):
    return dt.datetime.fromisoformat(value.replace("Z", "+00:00"))


def ledger(revision):
    request = urllib.request.Request(
        SITE + "/cards.json?revision=" + revision,
        headers={"User-Agent": f"pqai-ethereum-contribution-cards/1.0 (+https://github.com/{REPO})",
                 "Accept": "application/json"},
    )
    with urllib.request.urlopen(request, timeout=15) as response:
        return json.load(response)


def wait_for_credit(completed, revision):
    # The Worker runs every ten minutes and can ingest a newer replay first.
    for attempt in range(16):
        if attempt:
            time.sleep(60)
        try:
            data = ledger(revision)
        except OSError:
            continue
        if data["ingested"] or (data["replayedAt"] and timestamp(data["replayedAt"]) >= completed):
            return data["cards"]
    raise TimeoutError("The public credit ledger has not caught up with main")


def github(path, *args):
    return subprocess.check_output(
        ["gh", "api", f"repos/{REPO}/{path}", *args], text=True, timeout=45
    )


def comment(pull, handle, count):
    url = f"{SITE}/cards/{pull}"
    suffix = "th" if 11 <= count % 100 <= 13 else {1: "st", 2: "nd", 3: "rd"}.get(count % 10, "th")
    caption = (
        "I just made Ethereum a little more secure.\n"
        "Join the community movement at pqai-ethereum.org.\n\n"
        f"This is my {count}{suffix} contribution: pqai-ethereum.org/cards/{pull}"
    )
    encoded = urllib.parse.quote(caption, safe="")
    total = f"{count} contribution{'s' if count != 1 else ''}"
    medal = {10: "Bronze", 25: "Silver", 50: "Gold", 100: "Diamond"}.get(count)
    badge = f" **{medal} milestone!**" if medal else ""
    return (
        f"{MARKER}\n"
        f"Thanks, @{handle}! Your proof passed replay on main.{badge}\n\n"
        f'<a href="{url}"><img src="{url}.png" width="480" '
        f'alt="@{handle} · {total} to pqai-ethereum"></a>\n\n'
        f"[View card]({url}) · [Download PNG]({url}.png) · "
        f"[Share on X](https://twitter.com/intent/tweet?text={encoded}) · "
        f"[Share on LinkedIn]({url}#linkedin)"
    )


def publish(card):
    pull, handle, count = card["pull"], card["handle"], card["count"]
    if not (type(pull) is int and pull > 0 and type(count) is int and count > 0
            and isinstance(handle, str) and re.fullmatch(r"[a-zA-Z0-9-]{1,39}", handle)):
        raise ValueError("Invalid card metadata")
    pr = json.loads(github(f"pulls/{pull}"))
    if (not pr["merged_at"] or pr["base"]["ref"] != "main"
            or not pr["user"] or pr["user"]["login"].lower() != handle.lower()):
        print(f"Skipping #{pull}: no matching merged PR")
        return
    path = f"issues/{pull}/comments"
    pages = json.loads(github(path, "--paginate", "--slurp"))
    if any(c["user"]["login"] == "github-actions[bot]" and c["body"].startswith(MARKER)
           for page in pages for c in page):
        return
    github(path, "--method", "POST", "-f", "body=" + comment(pull, handle, count))
    print(f"Posted card on #{pull}")


def main():
    cards = wait_for_credit(timestamp(os.environ["REPLAYED_AT"]), os.environ["REVISION"])
    # Recover missed runs on the next push or daily replay without notifying
    # the entire historical leaderboard when the workflow first ships.
    cutoff = dt.datetime.now(dt.timezone.utc) - dt.timedelta(days=3)
    for card in cards:
        if timestamp(card["recordedAt"]) >= cutoff:
            publish(card)


if __name__ == "__main__":
    main()
