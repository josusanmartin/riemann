"""Check each ranked import in its own Lean file against the pinned CI runtime."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

catalog = Path(sys.argv[1]).resolve()
repo = catalog.parents[1]
entries = json.loads(catalog.read_text())
records = {r["id"]: r for r in json.loads((repo/"data/records.json").read_text())}
pins = json.loads((repo/"challenge/contract.json").read_text())["trustedUpstream"]
foundation_pins = {"Main": pins["rh"]["commit"], "Zeta23.Unconditional": pins["commit"]}
seen = set()
with TemporaryDirectory() as tmp:
    for entry in entries:
        module = entry["module"]
        if module in seen:
            raise ValueError(f"Duplicate catalog module {module}")
        seen.add(module)
        if entry["availability"] == "pilot":
            record = records[entry["recordId"]]
            source = repo / "submissions" / record["id"] / "proof/Solution.lean"
            if (record["status"] != "kernel-verified" or record["proofUrl"] != entry["sourceUrl"]
                or hashlib.sha256(source.read_bytes()).hexdigest() != entry["sourceSha256"]):
                raise ValueError(f"Pilot provenance mismatch for {module}")
            continue
        if entry["availability"] != "ranked" or entry["kind"] != "foundation":
            raise ValueError("Ranked record modules require a verified release in the worker")
        if "/" + foundation_pins[module] not in entry["sourceUrl"]:
            raise ValueError(f"Source revision differs from the pinned runtime for {module}")
        statements = [f'import {entry["module"]}']
        for theorem in entry["theorems"]:
            statements.append(f'example : {theorem["statement"]} := {theorem["name"]}')
        file = Path(tmp) / "Example.lean"
        file.write_text("\n".join(statements) + "\n")
        subprocess.run(["lean", file.name], cwd=tmp, check=True)
        print("Checked", entry["module"], flush=True)
