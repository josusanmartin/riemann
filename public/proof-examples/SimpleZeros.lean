import Zeta23.ThmD.Mult

open Zeta23

/-- Every simple zero on the critical line counts towards the simple-zero challenge. -/
theorem simpleOnLineToSimple (lo hi bound : ℝ) (h : bound ≤ (N0simple lo hi : ℝ)) :
    bound ≤ (Nsimple lo hi : ℝ) :=
  h.trans (Nat.cast_le.mpr (trivial_chain zetaSeam lo hi).2.2.2.1)

/-- Apply the transfer to Theorem D on a dyadic window. -/
example : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (ThmD.HD 1 - ε) * (Ncount T (2 * T) : ℝ) ≤ Nsimple T (2 * T) := by
  intro ε hε
  obtain ⟨T₀, h⟩ := ThmD.thmD₀_simple_mult ε hε
  exact ⟨T₀, fun T hT => simpleOnLineToSimple T (2 * T) _ (h T hT)⟩

/-- The same transfer works with the library's cumulative estimate. -/
example : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (ThmD.HD 1 - ε) * (Ncount 0 T : ℝ) ≤ Nsimple 0 T := by
  intro ε hε
  obtain ⟨T₀, h⟩ := ThmD.thmD₀_simple_mult_cumulative ε hε
  exact ⟨T₀, fun T hT => simpleOnLineToSimple 0 T _ (h T hT)⟩
