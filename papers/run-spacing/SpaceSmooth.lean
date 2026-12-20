import SpaceRows

namespace RunSpacing
open Finset Real
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

lemma sumUnit (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖∑ j ∈ range n, f j‖ ≤ n := by
  apply (norm_sum_le _ _).trans
  exact (sum_le_sum (fun j _ => hf j)).trans (by simp)

lemma shifted (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (d N : ℕ) :
    ‖(∑ j ∈ range N, f j) - ∑ j ∈ range N, f (d+j)‖ ≤ 2 * (d : ℝ) := by
  have h := sum_range_add f N d
  rw [Nat.add_comm N, sum_range_add] at h
  have e : (∑ j ∈ range N, f j) - ∑ j ∈ range N, f (d+j) =
      (∑ j ∈ range d, f j) - ∑ j ∈ range d, f (N+j) := by
    exact sub_eq_sub_iff_add_eq_add.mpr h.symm
  rw [e, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (sumUnit f hf d)
    (sumUnit (fun j => f (N+j)) (fun j => hf (N+j)) d))

omit [DecidableEq I] in
/-- Convert a multilinear bound for translates to a bound for the original interval.
The index type may have different indices with the same shift. -/
theorem smooth (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (d : I → ℕ) (D N : ℕ)
    (hd : ∀ i, d i ≤ D) {U : ℝ}
    (hu : ∀ j ∈ range N, ‖∑ i, f (d i + j)‖ ≤ U) :
    (Fintype.card I : ℝ) * ‖∑ j ∈ range N, f j‖ ≤
      Fintype.card I * (2 * (D : ℝ)) + N * U := by
  let t i := ∑ j ∈ range N, f (d i + j)
  let z := ∑ j ∈ range N, f j
  have h : (Fintype.card I : ℝ) * ‖z‖ = ‖(∑ i, (z - t i)) + ∑ i, t i‖ := by
    rw [sum_sub_distrib, sub_add_cancel, sum_const, card_univ, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  rw [h]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : I, 2 * (D : ℝ) := sum_le_sum fun i _ =>
        (shifted f hf (d i) N).trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast hd i) (by norm_num))
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  · unfold t
    rw [sum_comm]
    exact (norm_sum_le _ _).trans ((sum_le_sum hu).trans (by simp))

#print axioms smooth

end
end RunSpacing
