#!/usr/bin/env bash
# In a disposable Linux VM, exercise the production linking and kernel checks on a tiny interface.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
prefix=$(lean --print-prefix)
fixture=$(mktemp -d /opt/riemann-compact-control.XXXXXXXX)
trap 'rm -rf -- "$fixture"' EXIT
chmod 755 "$fixture"
cd "$fixture"
mkdir matcher
cp "$here/CompareOnly.lean" matcher/
cp "$here/matchrunner.toml" matcher/lakefile.toml
(cd matcher && lake build matchrunner)
mkdir -p runtime/{interface,foundation,compat,checker,deps/zeta} prepared/comparator/{ChallengeDeps,Challenge,Solution}
cp matcher/.lake/build/bin/matchrunner runtime/checker/
echo 'def fixtureValue : Nat := 1' > runtime/deps/zeta/ChallengeDeps.lean
(cd runtime/deps/zeta && lean -o ChallengeDeps.olean ChallengeDeps.lean)
echo 'import Init' > runtime/compat/LegacyFinsetSyntax.lean
(cd runtime/compat && lean -o LegacyFinsetSyntax.olean LegacyFinsetSyntax.lean)
printf 'axiom fixtureRH : True\ntheorem riemannHypothesis : True := fixtureRH\n' > runtime/interface/Main.lean
printf 'theorem fixtureRH : True := True.intro\ntheorem riemannHypothesis : True := fixtureRH\n' > runtime/foundation/Main.lean
for m in interface foundation; do (cd runtime/$m && lean -o Main.olean Main.lean); done
echo 'import ChallengeDeps
import Main' > prepared/comparator/ChallengeDeps/CandidateSpec.lean
for kind in Challenge Solution; do
  { echo 'import ChallengeDeps.CandidateSpec'
    for n in candidate_strict_improvement candidate_critical_line_bound candidate_critical_line_bound_cumulative; do
      echo "theorem $n : True := riemannHypothesis"
    done
  } > prepared/comparator/$kind/Candidate.lean
done
chmod -R a+rX,go-w runtime prepared
bash "$here/run-job.sh" "$PWD/prepared" "$PWD/runtime" "$prefix" 12G "$PWD/pass.json"
cp prepared/comparator/Solution/Candidate.lean original.lean
sed -i 's/candidate_critical_line_bound : True := riemannHypothesis/candidate_critical_line_bound : 1 = 1 := rfl/' prepared/comparator/Solution/Candidate.lean
if bash "$here/run-job.sh" "$PWD/prepared" "$PWD/runtime" "$prefix" 12G "$PWD/wrong.json"; then exit 30; fi
sed 's/candidate_critical_line_bound : True := riemannHypothesis/candidate_critical_line_bound : True := by sorry/' original.lean > prepared/comparator/Solution/Candidate.lean
if bash "$here/run-job.sh" "$PWD/prepared" "$PWD/runtime" "$prefix" 12G "$PWD/extra.json"; then exit 31; fi
test -f pass.json && test ! -e wrong.json && test ! -e extra.json
python3 - "$here/nanoda-release.json" pass.json <<'PY'
import json, pathlib, sys
pins, receipt = (json.loads(pathlib.Path(p).read_text()) for p in sys.argv[1:])
if receipt["nanoda"] != {"version": pins["version"], "sha256": pins["linuxX64Sha256"]}:
    raise ValueError("Positive control used a different independent checker")
PY
# Exercise archive extraction, transitive imports, linking and both kernels.
python3 - <<'PYTHON'
from zipfile import ZipFile
from pathlib import Path
src = Path("original.lean").read_text().replace(":= riemannHypothesis", ":= helperBound")
with ZipFile("control.zip", "w") as archive:
    archive.writestr("Solution.lean", "import MyProof.Bounds\n" + src)
    archive.writestr("MyProof/Bounds.lean", "import MyProof.Base\ntheorem helperBound : True := firstBound\n")
    archive.writestr("MyProof/Base.lean", "import ChallengeDeps.CandidateSpec\ntheorem firstBound : True := riemannHypothesis\n")
PYTHON
python3 -I "$here/project.py" unpack control.zip prepared/comparator/Project
cp prepared/comparator/Project/Solution.lean prepared/comparator/Solution/Candidate.lean
bash "$here/run-job.sh" "$PWD/prepared" "$PWD/runtime" "$prefix" 12G "$PWD/project.json"
test -s project.json
sed -i 's/:= riemannHypothesis/:= by sorry/' prepared/comparator/Project/MyProof/Base.lean
if bash "$here/run-job.sh" "$PWD/prepared" "$PWD/runtime" "$prefix" 12G "$PWD/project-sorry.json"; then exit 33; fi
test ! -e project-sorry.json
mv prepared/comparator/Project project-control
mkdir -p runtime/deps/compact/New
cp runtime/foundation/Main.lean runtime/deps/compact/New/Main.lean
(cd runtime/deps/compact && lean -o New/Main.olean New/Main.lean)
# The no-RH mode checks exactly three roots. The supplied Main must be unavailable.
touch prepared/comparator/no-rh
echo 'import ChallengeDeps' > prepared/comparator/ChallengeDeps/CandidateSpec.lean
sed 's/:= riemannHypothesis/:= True.intro/' original.lean > prepared/comparator/Challenge/Candidate.lean
cp prepared/comparator/Challenge/Candidate.lean prepared/comparator/Solution/Candidate.lean
bash "$here/run-job.sh" "$PWD/prepared" "$PWD/runtime" "$prefix" 12G "$PWD/no-rh.json"
grep -q '"foundation": "unconditional"' no-rh.json
{ echo 'import Main'; cat original.lean; } > prepared/comparator/Solution/Candidate.lean
if bash "$here/run-job.sh" "$PWD/prepared" "$PWD/runtime" "$prefix" 12G "$PWD/rh-leak.json"; then exit 32; fi
test ! -e rh-leak.json
{ echo 'import New.Main'; cat original.lean; } > prepared/comparator/Solution/Candidate.lean
if bash "$here/run-job.sh" "$PWD/prepared" "$PWD/runtime" "$prefix" 12G "$PWD/upstream-leak.json"; then exit 34; fi
test ! -e upstream-leak.json
sed '1a axiom riemannHypothesis : True' original.lean > prepared/comparator/Solution/Candidate.lean
if bash "$here/run-job.sh" "$PWD/prepared" "$PWD/runtime" "$prefix" 12G "$PWD/fake-rh.json"; then exit 35; fi
test ! -e fake-rh.json
