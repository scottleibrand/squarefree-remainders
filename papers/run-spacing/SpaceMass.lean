import SpaceRows

namespace RunSpacing
open Finset Real
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

variable {J K : Type} [Fintype J] [Fintype K]

omit [DecidableEq I] in
/-- Lower bound on the sum of squared kernel amplitudes at a given centre.
Rows are points, columns are frequencies. -/
lemma amplitude (A : I → J → ℂ) (C : ℝ)
    (hu : ∀ a j, ‖A a j‖ = 1)
    (hc : ∀ i j, i ≠ j → ‖∑ a, A a i * conj (A a j)‖ ≤ C)
    (hb : 0 ≤ C) (he : Fintype.card J * C ≤ (Fintype.card I : ℝ) / 2) :
    (Fintype.card J : ℝ) * (Fintype.card I / 2 : ℝ) ≤
      ∑ a, ‖∑ j, A a j‖^2 := by
  have row (i : J) : (Fintype.card I : ℝ) / 2 ≤
      ∑ j, (∑ a, A a i * conj (A a j)).re := by
    calc
      _ ≤ (Fintype.card I : ℝ) - Fintype.card J * C := by linarith
      _ = ∑ j : J, ((if i = j then (Fintype.card I : ℝ) else 0) - C) := by
        rw [sum_sub_distrib]
        simp
      _ ≤ _ := by
        refine sum_le_sum fun j _ => ?_
        by_cases h : i = j
        · subst j
          simp [Complex.mul_conj', hu, hb]
        · simp only [h, ↓reduceIte, zero_sub]
          exact (neg_le_neg (hc i j h)).trans ((abs_le.mp (Complex.abs_re_le_norm _)).1)
  have h := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  have zz : ∑ a, ‖∑ j, A a j‖^2 =
      ∑ i, ∑ j, (∑ a, A a i * conj (A a j)).re := by
    have z (a : I) : ‖∑ j, A a j‖^2 = ((∑ j, A a j) * conj (∑ j, A a j)).re := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp only [z, map_sum, sum_mul_sum, Complex.re_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  exact zz.symm ▸ h

omit [DecidableEq I] in
/-- Sum over the centres of the middle part of the arc. P indexes the points
in the target. The two analytic inputs are kernel mass and the tail estimate. -/
theorem mass (A : K → I → J → ℂ) (P : Finset I) (C D : ℝ)
    (hj : 0 < Fintype.card J) (hc0 : 0 ≤ C)
    (he : Fintype.card J * C ≤ (Fintype.card I : ℝ) / 2)
    (hu : ∀ z a j, ‖A z a j‖ = 1)
    (hc : ∀ z i j, i ≠ j → ‖∑ a, A z a i * conj (A z a j)‖ ≤ C)
    (hfull : ∀ a, ∑ z, ‖∑ j, A z a j‖^2 ≤ D * Fintype.card J)
    (hfar : ∀ a, a ∉ P → ∀ z, ‖∑ j, A z a j‖^2 ≤ (Fintype.card J : ℝ) / 4) :
    (Fintype.card K : ℝ) * Fintype.card I ≤ 4 * D * P.card := by
  let W z a := ‖∑ j, A z a j‖^2
  have low := sum_le_sum (s := univ) (fun z _ => amplitude (A z) C (hu z) (hc z) hc0 he)
  rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at low
  have high : ∑ a, ∑ z, W z a ≤ (P.card : ℝ) * (D * Fintype.card J) +
      Fintype.card I * (Fintype.card K * ((Fintype.card J : ℝ) / 4)) := by
    calc
      _ ≤ ∑ a : I, ((if a ∈ P then D * Fintype.card J else 0) +
          Fintype.card K * ((Fintype.card J : ℝ) / 4)) := by
        refine sum_le_sum fun a _ => ?_
        by_cases ha : a ∈ P
        · simp only [ha, ↓reduceIte]
          exact (hfull a).trans (le_add_of_nonneg_right (by positivity))
        · simp only [ha, ↓reduceIte, zero_add]
          exact (sum_le_sum (s := univ) (fun z _ => hfar a ha z)).trans (by simp)
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp [nsmul_eq_mul]
  have h := low.trans high
  have hj' : 0 < (Fintype.card J : ℝ) := by exact_mod_cast hj
  apply le_of_mul_le_mul_right _ hj'
  linarith only [h]

#print axioms mass

end
end RunSpacing
