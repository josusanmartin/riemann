"""Collect supervisor-owned receipts and phase metrics into a small progress file."""
import json
from pathlib import Path
import re
import sys

root = Path("/opt/import-pilot")
output = Path(sys.argv[1])
report = {"phase": "install", "metrics": {}, "receipts": {}}
for arm in ("producer","imported","bundled"):
    log = root / (arm + ".log")
    if log.is_file():
        report["phase"] = arm
        with log.open("rb") as f:
            f.seek(max(0, log.stat().st_size - 32768))
            lines = f.read().decode(errors="replace").splitlines()
        report["metrics"][arm] = [line for line in lines if re.fullmatch(r"PILOT [a-z]+ [\d.]+ \d+",line)]
        if len(sys.argv) > 2 and sys.argv[2] != "0" and not (root/"results"/(arm+".json")).exists():
            report["diagnostic"] = [line[:280] for line in lines[-14:]]
    metrics = root / "results" / (arm + ".metrics")
    if metrics.is_file():
        report["metrics"][arm] = metrics.read_text().splitlines()
    receipt = root / "results" / (arm + ".json")
    if receipt.is_file():
        report["receipts"][arm] = json.loads(receipt.read_text())
for filename in ["inputs.json","cache.sha256"]:
    f=root/"results"/filename
    if f.is_file():
        report[filename] = f.read_text().strip()
if len(sys.argv)>2: report["exit"] = int(sys.argv[2])
tmp = output.with_suffix(".new")
tmp.write_text(json.dumps(report,indent=2)+"\n")
tmp.replace(output)
