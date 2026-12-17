"""Read-only end-to-end publication check for a deployment or the scheduled main checkout."""
import json
import os
from pathlib import Path
import sys
import time
from urllib.parse import quote
from urllib.request import urlopen

def validate(track, rules, ledger, live):
    expected = [r for r in ledger if r["track"] == track and r["status"] == "kernel-verified"]
    current = expected[-1] if expected else None
    threshold = current["exactRational"] if current else rules["opening"]
    if (live["track"] != track or live["entryThreshold"] != threshold
            or live["includesRH"] != rules["rh"]):
        raise ValueError(f"{track} has a different threshold or foundation")
    def key(r):
        return (r["id"], r["exactRational"], r["proofUrl"], r["sourceUrl"]) if r else None
    if key(live["current"]) != key(current):
        raise ValueError(f"{track} current record differs from the ledger")
    if [key(r) for r in live["records"] if r["status"] == "kernel-verified"] != list(map(key, expected)):
        raise ValueError(f"{track} published history differs from the ledger")
    return current

def check(origin):
    ledger = json.loads(Path("data/records.json").read_bytes())
    boards = json.loads(Path("challenge/templates/boards.json").read_bytes())
    for track, rules in boards.items():
        url = f"{origin}/api/leaderboard?track={quote(track)}&check={time.time_ns()}"
        with urlopen(url, timeout=15) as response:
            current = validate(track, rules, ledger, json.load(response))
        if current:
            with urlopen(origin + "/submissions/" + quote(current["id"], safe=""), timeout=15) as response:
                if current["proofUrl"] not in response.read().decode():
                    raise ValueError(f"{track} latest detail page lacks the verified source link")
        print(track, current["id"] if current else "opening target", flush=True)

if __name__ == "__main__":
    origin = sys.argv[1] if len(sys.argv) > 1 else "https://www.riemannzeta.fun"
    for attempt in range(3):
        try:
            check(origin)
            break
        except (OSError, ValueError, KeyError, TypeError) as error:
            if attempt < 2:
                time.sleep(10)
                continue
            message = f"Publication check failed at {os.getenv('GITHUB_SHA','local')}. {error}. Compare the latest main deployment and public ledger before replaying a proof."
            print("::error::" + message)
            if summary := os.getenv("GITHUB_STEP_SUMMARY"):
                with open(summary, "a") as handle:
                    print(message, file=handle)
            sys.exit(1)
