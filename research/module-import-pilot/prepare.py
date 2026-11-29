"""Build two representations of the same noncompetitive follow-on proof."""
import hashlib
import json
from pathlib import Path
import sys

mode, root_arg = sys.argv[1:]
root = Path(root_arg)
repo = Path(__file__).resolve().parents[2]
track = "knausgard-rh-localised-85669"
roots = ("candidate_strict_improvement", "candidate_critical_line_bound", "candidate_critical_line_bound_cumulative")
module = "RecordLib.Prior"
if mode == "full":
    raw = (repo / "submissions" / track / "proof/Solution.lean").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "f59166a43c213667a6c9f381b7b95a7960a36bc4fcb1a07bb99ffc433c606f78"
    original = raw.decode()
    cut = original.rindex("noncomputable section\n\ntheorem candidate_strict_improvement")
    core = original[:cut].replace("import ChallengeDeps.CandidateSpec", "import LegacyFinsetSyntax\nimport ChallengeDeps", 1)
    # The parent keeps its published mathematical declarations and attribution.
    # The follow-on proves the slightly weaker 85.668% in both windows.
    template = (repo / "challenge/templates/CandidateSpec.lean.tmpl").read_text()
    spec = template.replace("{{CURRENT_EXPRESSION}}", "(85 : ℝ) / 100").replace("{{NUMERATOR}}", "85668").replace("{{DENOMINATOR}}", "100000")
    reference = (repo / "challenge/templates/Challenge.Candidate.lean").read_text()
    proofs = ["  norm_num [candidateKappa, currentRecordKappa]"]
    for window, projection in [("T (2*T)", 1), ("0 T", 2)]:
        proofs.append(f"""  intro ε hε
  obtain ⟨T₀, h⟩ := (Distinct67.record _root_.riemannHypothesis).{projection} ε hε
  refine ⟨T₀, fun T hT => ?_⟩
  have hbound := h T hT
  have hnonneg := Nat.cast_nonneg (α := ℝ) (Ncount {window})
  unfold candidateKappa
  linarith""")
    body = reference.split("import ChallengeDeps.CandidateSpec\n", 1)[1]
    assert body.count("  sorry") == len(proofs)
    for proof in proofs:
        body = body.replace("  sorry", proof, 1)
elif mode == "control":
    core = """import Main
namespace Prior
theorem bound (n : Nat) : n ≤ n + 2 ∧ True := ⟨by omega, riemannHypothesis⟩
end Prior
"""
    spec = "import Main\n"
    body = """theorem candidate_strict_improvement : 1 < 2 := by decide
theorem candidate_critical_line_bound (n : Nat) : n ≤ n + 3 := by
  have h := (Prior.bound n).1
  omega
theorem candidate_critical_line_bound_cumulative (n : Nat) : n ≤ n + 2 ∧ True :=
  Prior.bound n
"""
    reference = """import ChallengeDeps.CandidateSpec
theorem candidate_strict_improvement : 1 < 2 := by sorry
theorem candidate_critical_line_bound (n : Nat) : n ≤ n + 3 := by sorry
theorem candidate_critical_line_bound_cumulative (n : Nat) : n ≤ n + 2 ∧ True := by sorry
"""
else:
    raise ValueError(mode)
root.mkdir(parents=True, exist_ok=True)
(root / "Prior.lean").write_text(core)
# Lean imports must precede all declarations in the bundled program.
bundled = "import ChallengeDeps.CandidateSpec\n" + core + "\n" + body
imported = "import ChallengeDeps.CandidateSpec\nimport " + module + "\n" + body
for name, source in [("bundled", bundled), ("imported", imported)]:
    dest = root / name / "comparator"
    for folder, file, data in [("ChallengeDeps","CandidateSpec",spec), ("Challenge","Candidate",reference), ("Solution","Candidate",source)]:
        path = dest / folder / (file + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data)
print(json.dumps({"mode":mode,"coreBytes": len(core.encode()),"bundledBytes":len(bundled.encode()),"importedBytes":len(imported.encode())}))
