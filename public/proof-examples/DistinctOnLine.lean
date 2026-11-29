import Main
import Zeta23.ThmD.Mult

open Zeta23

/-- Transfer any distinct-zero estimate to the critical line in the same window. -/
theorem distinctToLine (lo hi bound : ℝ) (h : bound ≤ (Ndist lo hi : ℝ)) :
    bound ≤ (N0star lo hi : ℝ) := by
  rw [(RH_implies_all_on_line riemannHypothesis lo hi).2]
  exact h

/-- Reuse the published Theorem D constant in a cumulative window. -/
example : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (ThmD.GD 1 - ε) * (Ncount 0 T : ℝ) ≤ N0star 0 T := by
  intro ε hε
  obtain ⟨T₀, h⟩ := ThmD.thmD₀_dist_mult_cumulative ε hε
  exact ⟨T₀, fun T hT => distinctToLine 0 T _ (h T hT)⟩
