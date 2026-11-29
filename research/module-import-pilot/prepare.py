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
    child = repo / "submissions/knausgard-rh-localised-simple-71338"
    bundled = (child / "proof/Solution.lean").read_text()
    assert hashlib.sha256(bundled.encode()).hexdigest() == "698ea67279b5acf44fabe2c6087cee6bc4b467ed710f78050345db07ac3cc1f7"
    prior_id = json.loads((child / "verification/attestation.json").read_text())["previousRecordId"]
    prior = next(r for r in json.loads((repo/"data/records.json").read_text()) if r["id"] == prior_id)
    template = (repo / "challenge/templates/CandidateSpec.lean.tmpl").read_text()
    spec = template.replace("{{CURRENT_EXPRESSION}}", prior["exactExpression"]).replace("{{NUMERATOR}}", "71338").replace("{{DENOMINATOR}}", "100000")
    reference = (repo / "challenge/templates/Simple.Candidate.lean").read_text()
    new_lemmas = Path(__file__).with_name("SimpleTrack.lean.inc").read_text()
    body = new_lemmas + bundled[bundled.rindex("noncomputable section\n\ntheorem candidate_strict_improvement"):]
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
if mode == "control":
    bundled = "import ChallengeDeps.CandidateSpec\n" + core + "\n" + body
imported = "import ChallengeDeps.CandidateSpec\nimport " + module + "\n" + body
for name, source in [("bundled", bundled), ("imported", imported)]:
    dest = root / name / "comparator"
    for folder, file, data in [("ChallengeDeps","CandidateSpec",spec), ("Challenge","Candidate",reference), ("Solution","Candidate",source)]:
        path = dest / folder / (file + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data)
print(json.dumps({"mode":mode,"coreBytes": len(core.encode()),"bundledBytes":len(bundled.encode()),"importedBytes":len(imported.encode())}))
