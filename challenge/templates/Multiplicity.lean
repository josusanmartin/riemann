/- Shared counting tools for the Riemann leaderboards. -/
import Zeta23.Statement.SeamClosed
import Mathlib.Tactic

noncomputable section
namespace RiemannCounts
open Zeta23

/-- Count occurrences at locations of multiplicity one or two. -/
def low (a b : ℝ) : ℕ :=
  ∑ ρ ∈ (zerosIn_finite a b).toFinset, if zeroMult ρ ≤ 2 then zeroMult ρ else 0

/-- Each location contributes the square of its multiplicity. -/
def second (a b : ℝ) : ℕ :=
  ∑ ρ ∈ (zerosIn_finite a b).toFinset, (zeroMult ρ)^2

theorem two_low_of_second (a b : ℝ) :
    3 * Ncount a b ≤ 2 * low a b + second a b := by
  unfold Ncount low second
  rw [finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite a b), Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ρ _ => ?_
  by_cases hm : zeroMult ρ ≤ 2
  · rw [if_pos hm]
    have h : zeroMult ρ ≤ zeroMult ρ ^ 2 := Nat.le_self_pow (by decide) _
    omega
  · rw [if_neg hm, mul_zero, zero_add, pow_two]
    exact Nat.mul_le_mul_right _ (by omega)

theorem two_low_of_distinct (a b : ℝ) :
    3 * N0star a b ≤ 2 * low a b + Ncount a b := by
  have hs : N0star a b ≤ Ndist a b :=
    Set.ncard_le_ncard Set.inter_subset_left (zerosIn_finite a b)
  refine (Nat.mul_le_mul_left 3 hs).trans ?_
  unfold Ndist low Ncount
  rw [Set.ncard_eq_toFinset_card _ (zerosIn_finite a b),
    finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite a b), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have hc (s : Finset ℂ) : 3 * s.card = ∑ _ρ ∈ s, (3 : ℕ) := by simp [mul_comm]
  rw [hc]
  refine Finset.sum_le_sum fun ρ hρ => ?_
  have h := zetaSeam.one_le_mult ρ ((Set.Finite.mem_toFinset _).mp hρ).1
  split <;> omega

theorem low_of_distinct {a b d : ℝ}
    (h : d * (Ncount a b : ℝ) ≤ N0star a b) :
    ((3*d-1)/2) * (Ncount a b : ℝ) ≤ low a b := by
  have hs : 3 * (N0star a b : ℝ) ≤ 2 * (low a b : ℝ) + Ncount a b := by
    exact_mod_cast two_low_of_distinct a b
  linarith

theorem low_of_second {a b c : ℝ}
    (h : (second a b : ℝ) ≤ c * (Ncount a b : ℝ)) :
    ((3-c)/2) * (Ncount a b : ℝ) ≤ low a b := by
  have hs : 3 * (Ncount a b : ℝ) ≤ 2 * (low a b : ℝ) + second a b := by
    exact_mod_cast two_low_of_second a b
  linarith

theorem low_benchmark {a b ε : ℝ}
    (h : (second a b : ℝ) ≤ (1651/1250 + 2*ε) * (Ncount a b : ℝ)) :
    (2099/2500 - ε) * (Ncount a b : ℝ) ≤ low a b := by
  linarith [low_of_second h]

end RiemannCounts
end
