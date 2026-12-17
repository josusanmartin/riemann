"""Verifier releases must be coordinated with the live proof queue."""
import json
import subprocess
import sys
import time
from urllib.request import urlopen

def git(*args):
    return subprocess.check_output(["git", *args]).decode()

base, head = sys.argv[1:]
paths = set()
for ref in [base, head]:
    paths.update(json.loads(git("show", ref + ":challenge/contract.json"))["trustedPaths"])
paths.discard("data/records.json")
if git("diff", "--name-only", base, head, "--", *sorted(paths)):
    url = "https://raw.githubusercontent.com/josusanmartin/riemann/automation-queue/runtime/submission-queue.json"
    with urlopen(f"{url}?release={time.time_ns()}", timeout=15) as response:
        queue = json.load(response)
    if queue["active"] is not None or queue["pending"] != []:
        sys.exit("Verifier material changed with work in flight. Drain the queue and rerun before merging.")
    print("Verifier material changed. Queue idle at check time. Recheck immediately before merge.")
else:
    print("No change to verifier material.")
