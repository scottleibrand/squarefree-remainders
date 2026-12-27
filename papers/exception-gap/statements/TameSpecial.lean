import TameNormal

namespace ShiftGap.Price.Shortlist
open Finset Real Filter Envelope Protected.Moment Orders Protected.Moment.Tame
open scoped Classical
noncomputable section
variable {p q t j : ℕ} {S : Finset ℕ}

lemma transfer_caps {A : ℝ} (u : Assumptions exceptionalCount A) (h : 1 < j) :
    copiesAt j ≤ exp ((2*A+ordinaryTotal)*(1+log (len j))) := by
  have a : (copiesAt j:ℝ) ≤ (exceptionalCount j:ℝ)+1 := by
    exact_mod_cast (show copiesAt j ≤ exceptionalCount j+1 by
      rw [col_split];exact Nat.add_le_add_left (col_normal j) _)
  have lo := log_nonneg (len_ge j)
  have e := u.multiplicity j h
  have b : 2*exp (A*(1+log (len j))) ≤ exp ((2*A+ordinaryTotal)*(1+log (len j))) := by
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num)
      (exp_pos _).ne',log_exp,log_exp]
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),u.one,ordinaryTotal_nn]
  have g := one_le_exp_iff.mpr (show 0 ≤ A*(1+log (len j)) by have := constants u; positivity)
  exact (show (copiesAt j:ℝ) ≤ 2*exp (A*(1+log (len j))) from by linarith only [a,e,g]).trans b

lemma transfer_tail {A : ℝ} (u : Assumptions exceptionalCount A) :
    ∀ᶠ y : ℕ in atTop, ∀ S : Finset ℕ, (∀ j ∈ S, y ≤ j) →
      (∑ j ∈ S, (copiesAt j:ℝ)*(j:ℝ)⁻¹) ≤ (2*A+ordinaryTotal)/log (log y) := by
  filter_upwards [u.tail,Protected.Moment.Tame.decay (by norm_num : (0:ℝ)<1/4),eventually_ge_atTop 1]
    with y h d yp
  intro S hs
  let T := S.filter fun j => copiesAt j ≤ 2*exceptionalCount j
  have sub : T ⊆ S := filter_subset ..
  rw [←sum_sdiff sub,add_comm,add_div]
  refine add_le_add ?_ ?_
  · rw [mul_div_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h T (fun j hj => hs j (sub hj)))
      (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_filter.mp hj).2) (by positivity)
  have w : ∀ j ∈ S \ T, 2 * exceptionalCount j < copiesAt j := fun j hj =>
    lt_of_not_ge fun g => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,g⟩)
  apply (ordinary_tail y yp w (fun j hj => hs j (mem_sdiff.mp hj).1)).trans
  norm_num at d
  refine le_trans (mul_le_mul_of_nonneg_right d ordinaryTotal_nn) ?_
  exact le_of_eq (by ring)

theorem sparse_equiv : Sparse copiesAt ↔ Sparse exceptionalCount := by
  constructor
  · rintro ⟨A,u⟩
    have le (j) : (exceptionalCount j:ℝ) ≤ copiesAt j := by rw [col_split];simp
    refine ⟨A,u.one,fun j h => (le j).trans (u.multiplicity j h),?_⟩
    filter_upwards [u.tail] with y g
    intro S s
    exact (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (le j) (by positivity :
      0 ≤ (j:ℝ)⁻¹))).trans (g S s)
  rintro ⟨A,u⟩
  exact ⟨2*A+ordinaryTotal,by linarith [u.one,ordinaryTotal_nn],
    fun _ => transfer_caps u,transfer_tail u⟩

#print axioms sparse_equiv
end
end ShiftGap.Price.Shortlist
