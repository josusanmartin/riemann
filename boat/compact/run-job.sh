#!/usr/bin/env bash
# The supervisor owns inputs and both exports. Only the independent data checker can authorize success.
set -euo pipefail
umask 022
[[ $EUID == 0 ]]
prepared=$(realpath "${1:?prepared submission workspace}")
runtime=$(realpath "${2:?immutable worker runtime}")
prefix=$(realpath "${3:?Lean installation}")
memory=${4:?memory ceiling}
[[ "$memory" == 12G || "$memory" == 28G ]]
receipt=$(realpath -m "${5:?supervisor-owned receipt destination}")
here=$(cd "$(dirname "$0")" && pwd)
verification_seconds=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["verificationSeconds"])' "$here/time-limits.json")
export PATH="$prefix/bin:/usr/bin:/bin"
[[ $(lean --githash) == eb6cafb7290e8bd5f2937522d8d804f58f02bafc ]]
work=$(mktemp -d /var/lib/riemann-compact.XXXXXXXX)
jail=$(mktemp -d /var/lib/riemann-compact-root.XXXXXXXX)
active_unit=
cleanup() {
  if [[ -n "$active_unit" ]]; then systemctl stop "$active_unit.service" 2>/dev/null || true; fi
  rm -rf -- "$jail" "$work"
}
trap cleanup EXIT
trap 'exit 124' TERM INT
chmod 755 "$jail"
mkdir -p "$jail"/{dev,etc,proc,run,sys,tmp,usr,var/tmp}
chmod 1777 "$jail"/{tmp,var/tmp}
# Preserve the host's merged-/usr layout for the dynamic loader and shell.
for name in bin sbin lib lib64; do
  if [[ -L "/$name" ]]; then ln -s "$(readlink "/$name")" "$jail/$name"; fi
done
chmod 755 "$work"
install -d -m 755 "$work"/{spec/ChallengeDeps,ref,input/Solution}
install -d -m 700 -o proofcheck "$work/candidate"
install -m 444 "$prepared/comparator/Solution/Candidate.lean" "$work/input/Solution/Candidate.lean"
if [[ -d "$prepared/comparator/Project" ]]; then
  cp -R "$prepared/comparator/Project/." "$work/input/"
  rm "$work/input/Solution.lean"
fi
# Each module namespace must be rooted in one search directory for the Lean loader.
ln -s "$runtime/deps/zeta/ChallengeDeps.olean" "$work/spec/ChallengeDeps.olean"
{ echo 'import LegacyFinsetSyntax'; cat "$prepared/comparator/ChallengeDeps/CandidateSpec.lean"; } > "$work/spec/ChallengeDeps/CandidateSpec.lean"
install -m 444 "$prepared/comparator/Challenge/Candidate.lean" "$work/ref/Reference.lean"
foundation=compact
runtime_mounts="$runtime"
if [[ -f "$prepared/comparator/no-rh" ]]; then
  foundation=unconditional
  # The upstream project lives under deps/compact, separately from both Main wrappers.
  # Mount only the ordinary dependencies, even for projects with local imports.
  runtime_mounts="$runtime/compat $runtime/checker"
fi
base="$runtime/compat"
while read -r dep; do
  if [[ "$foundation" == unconditional ]]; then
    [[ "$dep" != "$runtime/deps/compact" ]] || continue
    runtime_mounts+=" $dep"
  fi
  base+=":$dep"
done < <(find "$runtime/deps" -mindepth 1 -maxdepth 1 -type d | sort)
base+=":$prefix/lib/lean"
clean="$work/spec:$base"
if [[ "$foundation" == compact ]]; then clean="$work/spec:$runtime/interface:$base"; fi
if [[ -f "$prepared/comparator/Multiplicity.lean" ]]; then
  install -m 444 "$prepared/comparator/Multiplicity.lean" "$work/spec/Multiplicity.lean"
  (cd "$work/spec" && LEAN_PATH="$clean" lean -j2 -o Multiplicity.olean Multiplicity.lean)
fi
# Build the independent reference before any candidate code executes.
(cd "$work/spec" && LEAN_PATH="$clean" lean -j2 -o ChallengeDeps/CandidateSpec.olean ChallengeDeps/CandidateSpec.lean)
read -ra primitives < "$here/required-targets.txt"
targets=(candidate_strict_improvement candidate_critical_line_bound candidate_critical_line_bound_cumulative)
if [[ "$foundation" == compact ]]; then targets=(riemannHypothesis "${targets[@]}"); fi
(cd "$work/ref" && LEAN_PATH="$clean" lean -j2 -o Reference.olean Reference.lean)
(cd "$work/ref" && LEAN_PATH="$work/ref:$clean" leanexport Reference -- "${primitives[@]}" "${targets[@]}") > "$work/reference.ndjson"

isolated() {
  local user=$1 directory=$2
  shift 2
  local unit="riemann-compact-$(cat /proc/sys/kernel/random/uuid)"
  local status=0
  active_unit=$unit
  systemd-run --unit="$unit" --quiet --wait --pipe --service-type=exec --uid="$user" \
    --working-directory="$directory" --setenv=PATH="$PATH" --setenv=LEAN_NUM_THREADS=2 --setenv=LEAN_ABORT_ON_PANIC=1 \
    -p "RootDirectory=$jail" -p MountAPIVFS=yes \
    -p "BindReadOnlyPaths=/usr -/etc/ld.so.cache $prefix $runtime_mounts $here $work" \
    -p PrivateNetwork=yes -p RestrictAddressFamilies=AF_UNIX -p 'SystemCallFilter=~@network-io' \
    -p SystemCallArchitectures=native -p SystemCallErrorNumber=EPERM -p NoNewPrivileges=yes -p ProtectSystem=strict -p ProtectHome=yes \
    -p PrivateTmp=yes -p PrivateDevices=yes -p ProtectProc=invisible -p ProtectControlGroups=yes \
    -p ProtectKernelTunables=yes -p RestrictSUIDSGID=yes -p KillMode=control-group -p UMask=0077 \
    -p "MemoryMax=$memory" -p MemorySwapMax=0 -p TasksMax=512 -p LimitFSIZE=8589934592 -p LimitSTACK=infinity \
    -p "RuntimeMaxSec=$verification_seconds" -p OOMPolicy=kill "$@" || status=$?
  if (( status != 0 )) && [[ $(systemctl show "$unit.service" -p Result --value) == oom-kill ]]; then
    touch "$receipt.oom"
  fi
  active_unit=
  return "$status"
}
# Exercise the same mount and syscall policy used for source elaboration.
# The probe file is writable by its Unix permissions, so the mount itself must deny the open.
touch "$work/spec/write-probe"
chmod 666 "$work/spec/write-probe"
isolated proofcheck "$work/input" -p "BindPaths=$work/candidate" -p "ReadWritePaths=$work/candidate" -- \
  /usr/bin/python3 -c '
import errno, os, socket, sys
if sys.argv[2] == "unconditional":
    for path in ("interface", "foundation", "deps/compact"):
        if os.path.exists(os.path.join(sys.argv[3], path)):
            raise SystemExit("Unexpected RH module in isolated runtime")
for create in (lambda: socket.socket(socket.AF_INET, socket.SOCK_STREAM), socket.socketpair):
    try:
        create()
    except PermissionError:
        continue
    raise SystemExit("Worker network filter is inactive")
try:
    os.close(os.open(sys.argv[1], os.O_WRONLY))
except OSError as error:
    if error.errno != errno.EROFS:
        raise
else:
    raise SystemExit("Worker mount is writable")
' "$work/spec/write-probe" "$foundation" "$runtime"
rm "$work/spec/write-probe"
# This directory is the only persistent write destination of the submitted Lean program.
echo "Compiling the submitted source ($foundation)."
compile_start=$SECONDS
compile=(lean -j2 --tstack=400000 -o "$work/candidate/Uploaded.olean" Solution/Candidate.lean)
if [[ -d "$prepared/comparator/Project" ]]; then
  compile=(/usr/bin/python3 -I "$here/project.py" compile "$work/candidate")
fi
isolated proofcheck "$work/input" -p "BindPaths=$work/candidate" -p "ReadWritePaths=$work/candidate" -- \
  env LEAN_PATH="$clean" "${compile[@]}"
echo "Source compilation completed in $((SECONDS - compile_start)) seconds."
link_start=$SECONDS
# lean encodes the input module name in its olean. Keep its name and expose only that regular file.
install -d -m 755 "$work/link/Solution"
[[ -f "$work/candidate/Uploaded.olean" && ! -L "$work/candidate/Uploaded.olean" ]]
install -m 444 "$work/candidate/Uploaded.olean" "$work/link/Solution/Candidate.olean"
linked="$work/link:$work/spec:$base"
if [[ -d "$prepared/comparator/Project" ]]; then
  # The compiled module directory is visible only after trusted imports and
  # only to the same unprivileged proof process, read-only during linking.
  linked="$linked:$work/candidate/modules"
fi
if [[ "$foundation" == compact ]]; then
  linked="$runtime/foundation:$linked"
  echo 'import Main' > "$work/link/Bundle.lean"
fi
echo 'import Solution.Candidate' >> "$work/link/Bundle.lean"
# Untrusted olean initialization is isolated too. Its output is only certificate data.
install -d -m 700 -o proofcheck "$work/bundle"
echo "Linking the proof bundle ($foundation)."
isolated proofcheck "$work/link" -p "BindPaths=$work/bundle" -p "ReadWritePaths=$work/bundle" -- \
  env LEAN_PATH="$linked" lean -j1 -o "$work/bundle/Bundle.olean" Bundle.lean
[[ -f "$work/bundle/Bundle.olean" && ! -L "$work/bundle/Bundle.olean" ]]
install -m 444 "$work/bundle/Bundle.olean" "$work/link/Bundle.olean"
isolated proofcheck "$work/link" -- env LEAN_PATH="$linked" leanexport Bundle -- \
  "${primitives[@]}" "${targets[@]}" > "$work/solution.ndjson"
chmod 444 "$work"/*.ndjson
echo "Link and export completed in $((SECONDS - link_start)) seconds."
replay_start=$SECONDS
echo 'Comparing both interval statements and replaying the sealed proof with nanoda and Lean.'
isolated referee "$work" -- /bin/bash "$here/check-export.sh" \
  "$work/reference.ndjson" "$work/solution.ndjson" "$runtime/checker/matchrunner" "$foundation"
echo "Comparison and kernel replay completed in $((SECONDS - replay_start)) seconds."
python3 - "$work" "$receipt" "$here/nanoda-release.json" "$foundation" <<'PYTHON'
import hashlib, json, pathlib, sys
work = pathlib.Path(sys.argv[1])
def digest(name):
    with (work / name).open("rb") as file:
        checksum = hashlib.sha256()
        while block := file.read(1024 * 1024):
            checksum.update(block)
        return checksum.hexdigest()
pins = json.loads(pathlib.Path(sys.argv[3]).read_text())
with open(sys.argv[2], "x") as out:
    json.dump({"foundation": sys.argv[4], "policyVersion": 3, "nanoda": {"version": pins["version"], "sha256": pins["linuxX64Sha256"]},
               "referenceSha256": digest("reference.ndjson"),
               "solutionSha256": digest("solution.ndjson")}, out)
PYTHON
