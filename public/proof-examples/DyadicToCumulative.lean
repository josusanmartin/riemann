import Zeta23.ThmD.Mult

open Zeta23

/-- Apply this to your distinct-on-line dyadic theorem to obtain the second window. -/
theorem cumulativeFromDyadic (k : ℝ)
    (dyadic : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (k - ε) * (Ncount T (2 * T) : ℝ) ≤ N0star T (2 * T)) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (k - ε) * (Ncount 0 T : ℝ) ≤ N0star 0 T :=
  cumulative_of_dyadic zetaSeam paperInputs_zeta.RvM
    (fun _ _ _ => N0star_add' zetaSeam) dyadic
