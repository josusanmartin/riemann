"""Process normalized Lean projects only. No package scripts, plugins or Lake builds."""
import graphlib
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile


def unpack(archive, dest):
    if archive.stat().st_size > 21_000_000:
        raise ValueError("Project ZIP too large")
    total = 0
    names = set()
    dest.mkdir()
    with zipfile.ZipFile(archive) as source:
        for info in source.infolist():
            name = info.filename
            root = name.split("/")[0].removesuffix(".lean").lower()
            if name != "Solution.lean" and root in {
                    "solution", "main", "bundle", "reference", "challenge", "challengedeps",
                    "multiplicity", "zeta23", "mathlib", "lean", "lake", "init", "std", "legacyfinsetsyntax"}:
                raise ValueError("Reserved module name")
            if (info.orig_filename != name or len(name) > 240
                    or not re.fullmatch(r"(?:[A-Za-z][A-Za-z0-9_']*/)*[A-Za-z][A-Za-z0-9_']*\.lean", name)
                    or name.lower() in names or Path(name).name.lower() == "lakefile.lean"
                    or info.compress_type != zipfile.ZIP_STORED
                    or (info.external_attr >> 16) & 0xf000 not in (0, 0x8000)):
                raise ValueError("Invalid normalized Lean source path or type")
            total += info.file_size
            names.add(name.lower())
            if len(names) > 1000 or info.file_size > 2_000_000 or total > 20_000_000:
                raise ValueError("Project exceeds the Lean source budget")
            data = source.read(info)
            if b"\0" in data or len(data) != info.file_size:
                raise ValueError("Invalid source length or NUL character")
            data.decode("utf-8")
            path = dest / name
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as file:
                file.write(data)
    if not (dest / "Solution.lean").is_file():
        raise ValueError("Missing Solution.lean")


def compile_project(out):
    # Runs entirely in the existing unprivileged proof sandbox. Use Lean's
    # own parser to resolve imports. Placeholder objects exist only for --deps.
    clean = os.environ["LEAN_PATH"]
    pinned = [Path(p) for p in clean.split(os.pathsep) if p]
    root = Path("Solution/Candidate.lean")
    sources = sorted(Path(".").rglob("*.lean"))
    placeholders = out / "deps"
    modules = {}
    for src in sources:
        if src == root:
            continue
        top = src.with_suffix("").parts[0]
        if top.lower() in {"solution", "main", "bundle", "reference", "challenge", "challengedeps", "multiplicity"} or any(
                (base / top).exists() or (base / (top + ".olean")).exists() for base in pinned):
            raise ValueError(f"{src} conflicts with a pinned namespace. Use a project namespace.")
        marker = placeholders / src.with_suffix(".olean")
        marker.parent.mkdir(parents=True, exist_ok=True)
        marker.touch(exist_ok=False)
        modules[marker] = src
    graph = {}
    scan = dict(os.environ, LEAN_PATH=clean + os.pathsep + str(placeholders))
    for src in sources:
        deps = subprocess.check_output(["lean", "--deps", str(src)], env=scan, text=True)
        graph[src] = {modules[Path(p)] for p in deps.splitlines() if Path(p) in modules}
    needed = set()
    todo = [root]
    while todo:
        src = todo.pop()
        if src not in needed:
            needed.add(src)
            todo.extend(graph[src])
    if len(needed) != len(sources):
        raise ValueError(f"Unused module {min(set(sources) - needed)}. Import it from Solution.lean or remove it.")
    order = graphlib.TopologicalSorter(graph).static_order()
    env = dict(os.environ, LEAN_PATH=clean + os.pathsep + str(out / "modules"))
    for i, src in enumerate(order, 1):
        output = out / "Uploaded.olean" if src == root else out / "modules" / src.with_suffix(".olean")
        output.parent.mkdir(exist_ok=True, parents=True)
        print(f"Compiling {i}/{len(sources)}: {src}", flush=True)
        subprocess.run(["lean", "-j2", "--tstack=400000", "-o", str(output), str(src)], check=True, env=env)


if __name__ == "__main__":
    if sys.argv[1] == "unpack":
        unpack(Path(sys.argv[2]), Path(sys.argv[3]))
    elif sys.argv[1] == "compile":
        compile_project(Path(sys.argv[2]))
    else:
        raise SystemExit("Unknown project operation")
