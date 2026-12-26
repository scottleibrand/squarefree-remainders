import SpreadPath

/-! Many dilates of a small-doubling subset overlap a fixed dilate. -/
namespace Spread
open Finset
open scoped Classical Pointwise
noncomputable section
variable {ι G : Type*} {H : Finset ι} {A : Finset G} {V : ι → Finset G} {K m : ℝ}

lemma incidence {S : Finset G} (sub : S ⊆ A) :
    ∑ x ∈ A, flag (x ∈ S) = size S := by
  rw [flag_sum,filter_mem_eq_inter,inter_eq_right.mpr sub]

lemma overlap (sub : ∀ a ∈ H, V a ⊆ A) (eq : ∀ a ∈ H, size (V a) = m) :
    (size H*m)^2 ≤ size A * ∑ a ∈ H, ∑ b ∈ H, size (V a ∩ V b) := by
  let w := fun x => ∑ a ∈ H, flag (x ∈ V a)
  have first : ∑ x ∈ A, w x = size H * m := by
    unfold w
    rw [sum_comm,← sum_scale]
    exact sum_congr rfl (fun i hi => (incidence (sub _ hi)).trans (eq _ hi))
  have second : ∑ x ∈ A, w x^2 = ∑ a ∈ H, ∑ b ∈ H, size (V a ∩ V b) := by
    unfold w
    simp_rw [sq,Finset.sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simp_rw [← flag_and,← mem_inter]
    exact incidence (inter_subset_left.trans (sub _ ha))
  have h := avg_square A w
  rwa [first,second] at h

lemma crowded (kp : 2 ≤ K) (mp : 0 < m) (hp : 0 < size H)
    (sub : ∀ a ∈ H, V a ⊆ A) (eq : ∀ a ∈ H, size (V a) = m)
    (up : size A ≤ K^5*m) :
    ∃ a ∈ H, ∃ T ⊆ H, size H/K^6 ≤ size T ∧
      ∀ b ∈ T, m/K^6 ≤ size (V a ∩ V b) := by
  have pos : 0 < K := by linarith
  have lo := (overlap sub eq).trans (mul_le_mul_of_nonneg_right up
    (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => size_nonneg _))))
  have le : ∑ _ ∈ H, (size H*m/K^5) ≤
      ∑ a ∈ H, ∑ b ∈ H, size (V a ∩ V b) := by
    apply le_of_mul_le_mul_left _ (show 0 < K^5*m by positivity)
    rw [sum_scale]
    exact le_trans (le_of_eq (by field_simp)) lo
  obtain ⟨a,ha,many⟩ := exists_le_of_sum_le (size_pos.mp hp) le
  let T := H.filter fun b => m/K^6 ≤ size (V a ∩ V b)
  have hi : ∑ b ∈ H, size (V a ∩ V b) ≤
      size H*(m/K^6) + size T*m := by
    have h : size T = ∑ b ∈ H, flag (m/K^6 ≤ size (V a ∩ V b)) := (flag_sum ..).symm
    rw [h,← sum_scale,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro b _
    by_cases good : m/K^6 ≤ size (V a ∩ V b)
    · rw [yes good,one_mul]
      exact ((size_mono inter_subset_left).trans_eq (eq a ha)).trans
        (le_add_of_nonneg_left (by positivity))
    rw [no good,zero_mul,add_zero]
    exact (lt_of_not_ge good).le
  refine ⟨a,ha,T,filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  apply le_of_mul_le_mul_right _ mp
  have t : size H*(m/K^6) + size H/K^6*m ≤ size H*m/K^5 := by
    field_simp
    linarith
  linarith only [t,many,hi]

end
end Spread
