#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
templates="$repo/challenge/templates"
cp "$templates/Multiplicity.lean" Multiplicity.lean
lean -o Multiplicity.olean Multiplicity.lean
printf 'import Multiplicity\n#print axioms RiemannCounts.low_benchmark\n#print axioms RiemannCounts.low_of_distinct\n#print axioms RiemannCounts.low_of_reciprocal\n#print axioms RiemannCounts.reciprocal_bound\n' > Audit.lean
lean Audit.lean | tee audit.log
if grep -Eq 'sorryAx|RiemannFoundation' audit.log; then exit 1; fi
for kind in Low Second; do
  { echo 'import Multiplicity'; sed -e 's/{{CURRENT_EXPRESSION}}/(2 : ℝ) \/ 3/' -e 's/{{NUMERATOR}}/9/' -e 's/{{DENOMINATOR}}/10/' "$templates/CandidateSpec.lean.tmpl"; } > ChallengeDeps/CandidateSpec.lean
  lean -o ChallengeDeps/CandidateSpec.olean ChallengeDeps/CandidateSpec.lean
  lean "$templates/$kind.Candidate.lean"
done
sed -e '/^import Main$/d' -e 's/{{CURRENT_EXPRESSION}}/(2 : ℝ) \/ 3/' -e 's/{{NUMERATOR}}/9/' -e 's/{{DENOMINATOR}}/10/' "$templates/CandidateSpec.lean.tmpl" > ChallengeDeps/CandidateSpec.lean
lean -o ChallengeDeps/CandidateSpec.olean ChallengeDeps/CandidateSpec.lean
lean "$templates/Challenge.Candidate.lean"
