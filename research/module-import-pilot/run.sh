#!/usr/bin/env bash
# Non-ranked experiment in a disposable Linux VM, using separate verifier invocations.
set -euo pipefail
mode=${1:?control or full}
root=${2:?fresh directory under /opt}
prefix=${3:?pinned Lean installation}
memory=${4:?per-process-group memory ceiling}
arm_set=${5:-both}
[[ $EUID == 0 && ( $mode == control || $mode == full ) && $root == /opt/* && ! -e "$root" ]]
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
export PATH="$prefix/bin:/usr/sbin:/usr/bin:/bin"
mkdir -p "$root/cache" "$root/results"
python3 "$here/prepare.py" "$mode" "$root/inputs" > "$root/results/inputs.json"
python3 "$here/worker.py" "$root/worker"
if [[ $mode == full ]]; then
  bash "$repo/boat/compact/install-runtime.sh" "$root/runtime" "$repo/challenge/compact-runtime.json"
else
  mkdir -p "$root"/{matcher,runtime/{checker,interface,foundation,compat,deps/zeta}}
  cp "$root/worker/CompareOnly.lean" "$root/matcher"
  cp "$root/worker/matchrunner.toml" "$root/matcher/lakefile.toml"
  (cd "$root/matcher" && lake build matchrunner)
  cp "$root/matcher/.lake/build/bin/matchrunner" "$root/runtime/checker"
  echo 'def fixtureValue : Nat := 1' > "$root/runtime/deps/zeta/ChallengeDeps.lean"
  echo 'import Init' > "$root/runtime/compat/LegacyFinsetSyntax.lean"
  printf 'axiom fixtureRH : True\ntheorem riemannHypothesis : True := fixtureRH\n' > "$root/runtime/interface/Main.lean"
  printf 'theorem fixtureRH : True := True.intro\ntheorem riemannHypothesis : True := fixtureRH\n' > "$root/runtime/foundation/Main.lean"
  for file in deps/zeta/ChallengeDeps compat/LegacyFinsetSyntax interface/Main foundation/Main; do
    (cd "$root/runtime/$(dirname "$file")" && lean -o "$(basename "$file").olean" "$(basename "$file").lean")
  done
fi
for user in proofcheck referee; do
  id "$user" >/dev/null 2>&1 || useradd --create-home --shell /usr/sbin/nologin "$user"
done
chmod -R a+rX,go-w "$root"
run_arm() {
  local arm=$1 inputs=$2
  shift 2
  echo "Starting $arm"
  PILOT_ARM="$arm" bash "$root/worker/run-job.sh" "$inputs" "$root/runtime" "$prefix" "$memory" \
    "$root/results/$arm.json" "$root/cache" "$@" >"$root/$arm.log" 2>&1 || {
    tail -c 1500 "$root/$arm.log" >&2
    return 1
  }
  awk '/^PILOT [a-z]+ [0-9.]+ [0-9]+$/{print}' "$root/$arm.log" > "$root/results/$arm.metrics"
  cat "$root/results/$arm.metrics"
}
if [[ $arm_set == imported || $arm_set == both ]]; then
  run_arm producer "$root/inputs/imported" "$root/inputs/Prior.lean"
  cp "$root/cache/manifest.sha256" "$root/results/cache.sha256"
  run_arm imported "$root/inputs/imported"
fi
if [[ $arm_set == bundled || $arm_set == both ]]; then
  run_arm bundled "$root/inputs/bundled"
fi
if [[ $mode == control ]]; then
  printf '\0' >> "$root/cache/Prior.olean"
  if run_arm imported-corrupt "$root/inputs/imported"; then exit 42; fi
  grep -q 'Prior.olean: FAILED' "$root/imported-corrupt.log"
  sed -i 's/⟨by omega, riemannHypothesis⟩/by sorry/' "$root/inputs/Prior.lean"
  run_arm producer-invalid "$root/inputs/imported" "$root/inputs/Prior.lean"
  if run_arm imported-unproved "$root/inputs/imported"; then exit 43; fi
  grep -Eiq 'sorryAx|disallowed axiom|unpermitted axiom' "$root/imported-unproved.log"
  test ! -e "$root/results/imported-unproved.json"
  printf '%s\n' 'Corrupt cache and unproved dependency both rejected.' > "$root/results/controls.txt"
fi
python3 - "$root/results" "$arm_set" <<'PY'
import json, pathlib,sys
root=pathlib.Path(sys.argv[1])
arms = ["imported","bundled"] if sys.argv[2] == "both" else [sys.argv[2]]
for arm in arms:
    receipt=json.loads((root/(arm+".json")).read_text())
    assert receipt["policyVersion"] == 3 and receipt["nanoda"]["version"]=="0.4.32"
    print(arm, receipt["solutionSha256"])
if len(arms) == 2: assert json.loads((root/"imported.json").read_text())["referenceSha256"] == json.loads((root/"bundled.json").read_text())["referenceSha256"]
PY
