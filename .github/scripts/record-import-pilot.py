"""Run one archived-source qualification in a disposable Boat worker, without a leaderboard write."""
import json
import os
from pathlib import Path
import re
import time
import urllib.error
import urllib.request

base = "https://boat.dev/api/v1"
revision = os.environ["GITHUB_SHA"]
if not re.fullmatch(r"[a-f0-9]{40}", revision):
    raise ValueError("Invalid verifier revision")
token = os.environ["BOAT_TEST_KEY"]

def api(path, method="GET", data=None, idempotency=None):
    headers = {"Authorization": "Bearer " + token, "Content-Type": "application/json"}
    if idempotency:
        headers["Idempotency-Key"] = idempotency
    request = urllib.request.Request(base + path, method=method, headers=headers,
                                     data=None if data is None else json.dumps(data).encode())
    for attempt in range(4):
        try:
            with urllib.request.urlopen(request, timeout=45) as response:
                result = json.load(response)
            break
        except urllib.error.HTTPError as error:
            if error.code not in (429, 500, 502, 503, 504) or attempt == 3:
                raise
        except (TimeoutError, urllib.error.URLError):
            if attempt == 3:
                raise
        time.sleep(2 ** attempt)
    if result.get("ok") is not True:
        raise RuntimeError("Boat did not confirm " + path)
    return result

# One sandbox only. 3h15m at $0.20/hour plus at most $0.07 for one start.
lifetime = 11700
if os.environ.get("GITHUB_RUN_ATTEMPT") != "1": raise RuntimeError("A second allocation needs separate approval")
setup = f"""set -euo pipefail
cd "$HOME"
git init -q judge
git -C judge fetch -q --depth=1 https://github.com/josusanmartin/riemann.git {revision}
git -C judge checkout -q --detach FETCH_HEAD
test "$(git -C judge rev-parse HEAD)" = {revision}
bash judge/research/module-import-pilot/boat.sh > pilot-operator.log 2>&1"""
request = {"type": "xlarge", "name": "Non-ranked theorem import benchmark", "org": "personal",
           "environment": "riemann-production", "visibility": "private", "noEnv": True,
           "snapshots": False, "monitoring": False, "ttlSeconds": lifetime,
           "labels": {"service":"riemann", "kind":"import-pilot", "revision":revision}, "setupScript":setup}
worker = api("/sandboxes", "POST", request, "record-import-pilot-" + os.environ["GITHUB_RUN_ID"])["sandbox"]["id"]
if not re.fullmatch(r"bx_[23456789abcdefghjkmnpqrstuvwxyz]{8}", worker):
    raise ValueError("Missing Boat worker identity")
endpoint = "/sandboxes/" + worker
print("Module import pilot worker", worker, flush=True)
out = Path("benchmark-evidence")
out.mkdir(exist_ok=True)
(out/"worker.json").write_text(json.dumps({"id":worker,"revision":revision,"ttlSeconds":lifetime}))
try:
    deadline = time.monotonic() + lifetime - 45
    prev = None
    while time.monotonic() < deadline:
        box = api(endpoint)["sandbox"]
        if box.get("holdsCreatorLogins") is not False or box.get("snapshots") is not False or box.get("environment") != "riemann-production":
            raise RuntimeError("Unexpected sandbox isolation")
        progress = {}
        try:
            progress = json.loads(api(endpoint+"/files?path=pilot-progress.json&encoding=utf8")["content"])
            (out/"progress.json").write_text(json.dumps(progress,indent=2))
        except urllib.error.HTTPError as e:
            if e.code not in (400,404,409): raise
        phase = (box.get("setupStatus"),progress.get("phase"),list(progress.get("receipts",{})))
        if phase != prev:
            print("Pilot status",phase,flush=True); prev=phase
        if progress.get("exit") == 0:
            runs = progress["receipts"]
            expected = json.loads(Path("submissions/knausgard-rh-localised-simple-71338/verification/attestation.json").read_text())["compactReplay"]
            for arm in ("bundled","imported"):
                if runs[arm]["referenceSha256"] != expected["referenceSha256"] or runs[arm]["nanoda"] != expected["nanoda"]:
                    raise RuntimeError("Pilot reference or checker differs from published receipt")
            print("Both real arms passed independent replay.",flush=True)
            break
        if "exit" in progress or box.get("setupStatus") in ("failed","done") or box.get("state") in ("archived","error","cancelled"):
            try: (out/"diagnostic.txt").write_text(api(endpoint+"/files?path=pilot-operator.log&encoding=utf8")["content"][-3000:])
            except urllib.error.HTTPError: pass
            raise RuntimeError("Pilot ended without both matching receipts")
        time.sleep(35)
    else: raise TimeoutError("Time budget reached")
finally:
    try:
        usage = api(endpoint + "/usage")
        fields = ("sandboxType", "since", "until", "seconds", "secondsPerDollar", "billingMultiplier", "dollars", "running")
        (out/"usage.json").write_text(json.dumps({k: usage.get(k) for k in fields}, indent=2) + "\n")
        print("Boat reported machine usage in dollars:", usage.get("dollars"), flush=True)
    except urllib.error.HTTPError as error:
        if error.code not in (403, 404):
            raise
        print("Usage is unavailable to the scoped key. The configured worker auto-stop applies.", flush=True)
    finally:
        try:
            api(endpoint + "/stop", "POST", {})
        except urllib.error.HTTPError as error:
            if error.code != 409:
                raise
        for _ in range(12):
            try:
                stopped = api(endpoint)["sandbox"]["state"] in ("stopped", "archived", "deleted")
            except urllib.error.HTTPError as error:
                if error.code != 404:
                    raise
                # Environment-scoped keys can lose direct visibility immediately after a successful stop.
                boxes = api("/sandboxes?label=kind%3Dimport-pilot")["sandboxes"]
                stopped = not any(box["id"] == worker and box.get("state") not in ("archived", "stopped", "deleted") for box in boxes)
            if stopped:
                print("Boat shutdown confirmed", flush=True)
                break
            time.sleep(5)
        else:
            raise RuntimeError("Boat shutdown has not yet been confirmed")
