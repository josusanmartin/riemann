"""Check each ranked import in its own Lean file against the pinned CI runtime."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

catalog = Path(sys.argv[1]).resolve()
repo = catalog.parents[1]
entries = json.loads(catalog.read_text())
records = {r["id"]: r for r in json.loads((repo/"data/records.json").read_text())}
pins = json.loads((repo/"challenge/contract.json").read_text())["trustedUpstream"]
foundation_pins = {"Main": pins["rh"]["commit"], "Zeta23.Unconditional": pins["commit"], "Zeta23.ThmD.Mult": pins["commit"]}
seen = set()
checked_examples = set()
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
        if module == "Multiplicity":
            source = repo / "challenge/templates/Multiplicity.lean"
            if hashlib.sha256(source.read_bytes()).hexdigest() != entry["sourceSha256"]:
                raise ValueError("The catalog must pin the checked counting module")
        elif "/" + foundation_pins[module] not in entry["sourceUrl"]:
            raise ValueError(f"Source revision differs from the pinned runtime for {module}")
        statements = [f'import {entry["module"]}']
        for theorem in entry["theorems"]:
            statements.append(f'example : {theorem["statement"]} := {theorem["name"]}')
        file = Path(tmp) / "Example.lean"
        file.write_text("\n".join(statements) + "\n")
        subprocess.run(["lean", file.name], cwd=tmp, check=True)
        print("Checked", entry["module"], flush=True)
        for example in entry.get("examples", []):
            match = re.fullmatch(r"https://www\.riemannzeta\.fun/proof-examples/([A-Za-z0-9]+\.lean)", example["url"])
            if not match:
                raise ValueError(f"Invalid example URL: {example['url']}")
            name = match.group(1)
            source = repo / "public/proof-examples" / name
            local = Path(tmp) / name
            local.write_bytes(source.read_bytes())
            subprocess.run(["lean", "-DwarningAsError=true", name], cwd=tmp, check=True)
            checked_examples.add(name)
            print("Checked", name, flush=True)

published_examples = {p.name for p in (repo / "public/proof-examples").glob("*.lean")}
if published_examples != checked_examples:
    raise ValueError("Each published example must be checked through the ranked catalog")
