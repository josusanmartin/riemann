"""Check each ranked import in its own Lean file against the pinned CI runtime."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

entries = json.loads(Path(sys.argv[1]).read_text())
with TemporaryDirectory() as tmp:
    for entry in entries:
        if entry["availability"] == "pilot":
            continue
        if entry["availability"] != "ranked" or entry["kind"] != "foundation":
            raise ValueError("Ranked record modules require a verified release in the worker")
        statements = [f'import {entry["module"]}']
        for theorem in entry["theorems"]:
            statements.append(f'example : {theorem["statement"]} := {theorem["name"]}')
        file = Path(tmp) / "Example.lean"
        file.write_text("\n".join(statements) + "\n")
        subprocess.run(["lean", file.name], cwd=tmp, check=True)
        print("Checked", entry["module"], flush=True)
