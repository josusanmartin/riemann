import Zeta23.ThmD.Mult

open Zeta23

/-- Turn a dyadic simple-on-line estimate into the required cumulative estimate. -/
theorem simpleOnLineCumulative (k : ℝ)
    (dyadic : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (k - ε) * (Ncount T (2 * T) : ℝ) ≤ N0simple T (2 * T)) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (k - ε) * (Ncount 0 T : ℝ) ≤ N0simple 0 T :=
  cumulative_of_dyadic zetaSeam paperInputs_zeta.RvM
    (fun _ _ _ => N0simple_add' zetaSeam) dyadic

-- Replace the Theorem D estimate with your improved dyadic proof.
example : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (ThmD.HD 1 - ε) * (Ncount 0 T : ℝ) ≤ N0simple 0 T :=
  simpleOnLineCumulative _ ThmD.thmD₀_simple_mult
