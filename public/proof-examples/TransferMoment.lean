import Multiplicity

open Zeta23 RiemannCounts

-- Apply in (0, T] and (T, 2*T] separately. Supply your own analytic bound h.
example {a b C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε)
    (h : (second a b : ℝ) ≤ (C + ε) * (Ncount a b : ℝ)) :
    ((3 - (C + ε))/2) * (Ncount a b : ℝ) ≤ low a b ∧
    (1/C - ε) * (second a b : ℝ) ≤ Ncount a b :=
  ⟨low_of_second h, reciprocal_bound hC hε h⟩
