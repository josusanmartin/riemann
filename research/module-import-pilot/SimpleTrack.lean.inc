/- Kristian Muri Knausgård. Apache-2.0. Extracted from the final packed block of
   knausgard-rh-localised-simple-71338; the parent module imports the shared development. -/
open scoped BigOperators
section Src_SimpleTrack

namespace ThirdMoment

theorem two_Ndist_le (T₁ T₂ : ℝ) :
    2 * (Zeta23.Ndist T₁ T₂ : ℝ) ≤ (Zeta23.Ncount T₁ T₂ : ℝ) + (Zeta23.Nsimple T₁ T₂ : ℝ) := by
  rw [Ndist_eq, Ncount_eq, Nsimple_eq]
  have h : ∀ ρ ∈ zerosFinset T₁ T₂,
      (2 : ℝ) ≤ (Zeta23.zeroMult ρ : ℝ) + (if Zeta23.zeroMult ρ = 1 then 1 else 0) := by
    intro ρ hρ
    have h1 := one_le_mult_of_mem hρ
    split_ifs with h
    · rw [h]
      norm_num
    · have h2 : 2 ≤ Zeta23.zeroMult ρ := by omega
      have h2' : (2 : ℝ) ≤ Zeta23.zeroMult ρ := by exact_mod_cast h2
      linarith
  have hsum := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

theorem two_N0star_le (T₁ T₂ : ℝ) :
    2 * (Zeta23.N0star T₁ T₂ : ℝ) ≤ (Zeta23.Ncount T₁ T₂ : ℝ) + (Zeta23.Nsimple T₁ T₂ : ℝ) := by
  have hsub : Zeta23.N0star T₁ T₂ ≤ Zeta23.Ndist T₁ T₂ := by
    unfold Zeta23.N0star Zeta23.Ndist
    exact Set.ncard_le_ncard Set.inter_subset_left (Zeta23.zerosIn_finite T₁ T₂)
  have hsub' : (Zeta23.N0star T₁ T₂ : ℝ) ≤ Zeta23.Ndist T₁ T₂ := by exact_mod_cast hsub
  have h := two_Ndist_le T₁ T₂
  linarith

end ThirdMoment

end Src_SimpleTrack
