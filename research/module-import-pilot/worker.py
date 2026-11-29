"""Overlay the pilot on the audited runner. Fail if its isolation code drifts."""
import hashlib
import shutil
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
repo = here.parents[1]
dest = Path(sys.argv[1])
shutil.copytree(repo / "boat/compact", dest)
runner = dest / "run-job.sh"
s = runner.read_text()
assert hashlib.sha256(runner.read_bytes()).hexdigest() == "90ad0c0ee3337a6f5dc41391727495ae5b877b6de36496e17aa5fa7aeafc474d"
assert hashlib.sha256((dest / "check-export.sh").read_bytes()).hexdigest() == "04414669a3496eefa4b9e2799e70f903c1ce6f2d24a2e46a08ddfabcc92d2fbd"
# The standard hosted Linux runner has 16 GB total; leave room for the OS.
s = s.replace('|| "$memory" == 28G', '|| "$memory" == 14G || "$memory" == 28G')
i = s.index("# This directory is the only persistent write destination")
s = s[:i] + '''# Pilot-only operator arguments: immutable parent source and an empty cache, or an existing cache.
cache=$(realpath "${6:?operator cache}")
prior="${7:-}"
mkdir -p "$work/imports/RecordLib"
if [[ -n "$prior" ]]; then
  mkdir -p "$work/producer/RecordLib"
  install -m 444 "$prior" "$work/producer/RecordLib/Prior.lean"
  install -d -m 700 -o proofcheck "$work/producer-out"
  isolated proofcheck "$work/producer" -p "BindPaths=$work/producer-out" -p "ReadWritePaths=$work/producer-out" -- \\
    env LEAN_PATH="$runtime/interface:$base" /usr/bin/time -f 'PILOT producer %e %M' lean -j2 --tstack=400000 -o "$work/producer-out/Prior.olean" RecordLib/Prior.lean
  [[ -f "$work/producer-out/Prior.olean" && ! -L "$work/producer-out/Prior.olean" ]]
  install -m 444 "$work/producer-out/Prior.olean" "$cache/Prior.olean"
  (cd "$cache" && sha256sum Prior.olean > manifest.sha256)
  exit 0
fi
if [[ "$PILOT_ARM" == imported* ]]; then
  (cd "$cache" && sha256sum -c manifest.sha256)
  install -m 444 "$cache/Prior.olean" "$work/imports/RecordLib/Prior.olean"
  clean="$work/imports:$clean"
fi
''' + s[i:]
s = s.replace('env LEAN_PATH="$clean" lean -j2 --tstack=', '''env LEAN_PATH="$clean" /usr/bin/time -f 'PILOT consumer %e %M' lean -j2 --tstack=''')
s = s.replace('linked="$runtime/foundation:$work/link:$work/spec:$base"', 'linked="$runtime/foundation:$work/link:$work/imports:$work/spec:$base"')
s = s.replace('env LEAN_PATH="$linked" leanexport Bundle', '''env LEAN_PATH="$linked" /usr/bin/time -f 'PILOT export %e %M' leanexport Bundle''')
runner.write_text(s)
checker = dest / "check-export.sh"
s = checker.read_text().replace('"$matcher" "$reference" "$solution"', '''/usr/bin/time -f 'PILOT compare %e %M' "$matcher" "$reference" "$solution"''').replace('"$prefix/bin/nanoda_bin" nanoda.json','''/usr/bin/time -f 'PILOT nanoda %e %M' "$prefix/bin/nanoda_bin" nanoda.json''').replace('leanchecker --from-export "$solution"','''/usr/bin/time -f 'PILOT leanchecker %e %M' leanchecker --from-export "$solution"''')
checker.write_text(s)
