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


import sys
mode=sys.argv[1]
if mode=='launch':
    setup = '''set -euo pipefail
cd "$HOME"
cat > measure-xl.sh <<'SCRIPT'
''' + Path('.github/scripts/measure-xl.sh').read_text() + '''SCRIPT
rc=0
bash measure-xl.sh > outer.log 2>&1 || rc=$?
for file in outer.log riemann-bootstrap.log riemann-proof.log; do
  if test -f "$file"; then tail -c 850 "$file"; fi
done > qualification-diagnostic.txt
exit "$rc"'''
    request = {"type":"xlarge", "name":"Independent 32 GB qualification", "org":"personal",
        "environment":"riemann-production", "visibility":"private", "noEnv":True,
        "snapshots":False, "monitoring":False, "ttlSeconds":12000,
        "labels":{"service":"riemann","kind":"qualification","revision":revision},"setupScript":setup}
    worker=api("/sandboxes","POST",request,"xl-qualification-"+os.environ["GITHUB_RUN_ID"])["sandbox"]["id"]
else:
    worker=os.environ["WORKER"]
if not re.fullmatch(r"bx_[23456789abcdefghjkmnpqrstuvwxyz]{8}", worker):
    raise ValueError("Missing Boat worker identity")
endpoint = "/sandboxes/" + worker
print("Qualification worker", worker, flush=True)

def file(name):
    return api(endpoint + "/files?path=" + name + "&encoding=utf8")["content"]
if mode=='launch':
    with open(os.environ["GITHUB_OUTPUT"],"a") as out: print("worker="+worker,file=out)
    sys.exit(0)
if mode=='stop':
    try:
        try:
            journal = api(endpoint + "/files?path=riemann-stages.tsv&encoding=utf8")["content"]
            Path("canary-stages.tsv").write_text(journal[:8192])
        except (KeyError, urllib.error.HTTPError):
            pass
        usage = api(endpoint + "/usage")
        fields = ("sandboxType", "since", "until", "seconds", "secondsPerDollar", "billingMultiplier", "dollars", "running")
        Path("canary-usage.json").write_text(json.dumps({k: usage.get(k) for k in fields}, indent=2) + "\n")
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
                boxes = api("/sandboxes?label=kind%3Dqualification")["sandboxes"]
                stopped = not any(box["id"] == worker and box.get("state") not in ("archived", "stopped", "deleted") for box in boxes)
            if stopped:
                print("Boat shutdown confirmed", flush=True)
                break
            time.sleep(5)
        else:
            raise RuntimeError("Boat shutdown has not yet been confirmed")

    sys.exit(0)
for i in range(750):
    box=api(endpoint)["sandbox"]
    if box.get("holdsCreatorLogins") is not False or box.get("snapshots") is not False or box.get("environment")!="riemann-production":
        raise RuntimeError("Unexpected worker isolation")
    if box['state'] in ('stopped','archived','error') or box.get('setupStatus')=='failed':
        for line in file('qualification-diagnostic.txt').splitlines():print("diagnostic |",line[:340])
        raise RuntimeError("Benchmark run failed")
    if mode=='micro':
        try:
            print("Timing",json.loads(file("bench.json")),flush=True)
            print("Stage",file("riemann-stages.tsv")[:512])
            break
        except urllib.error.HTTPError as error:
            if error.code!=404:raise
        if i>=40:break
        time.sleep(8)
        continue
    if box.get("setupStatus")=="done":
        print("Stage",file("riemann-stages.tsv")[:1500])
        a=json.loads(file('compact-attestation.json'))
        b=json.loads(Path('submissions/beiyi-knausgard-localised-36/verification/attestation.json').read_text())
        print("Verified",a['verifiedAt'],a['kernels'],a['compactReplay'])
        diffs=[k for k in set(a)|set(b) if a.get(k)!=b.get(k) and k!='verifiedAt']
        print('Different fields',diffs)
        assert not diffs
        break
    time.sleep(16)
else:raise TimeoutError("Qualification deadline")
