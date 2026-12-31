import BendCenter
import TripleJoinHeight

/- Cross-branch module, built with the publication entropy lemmas. -/
namespace TripleBend
open TripleEntropy TripleCount Real MeasureTheory Set
noncomputable section

lemma expensive {x y : ℝ} (h : 1 ≤ x) (e : x ≤ y) :
    x-1-log x ≤ y-1-log y := by
  have p : 0 < x := by linarith
  have r := log_le_sub_one_of_pos (div_pos (p.trans_le e) p)
  rw [log_div (p.trans_le e).ne' p.ne'] at r
  have k : y/x-1 ≤ y-x := by
    rw [sub_le_iff_le_add,div_le_iff₀ p]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]
  linarith

lemma flatLower {v : ℝ} (h : 9867/10000 ≤ v) : 499/100000 ≤ 3/2*loss v (log 3) := by
  have h1 : log (108398/100000) ≤ 8065/100000 := by
    rw [log_le_iff_le_exp (by norm_num)]
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have a : 108398/100000 ≤ v*log 3 := by
    nlinarith [mul_le_mul h log_three_gt_d9.le (by norm_num) (by linarith)]
  have b := expensive (by norm_num) a
  unfold loss
  linarith

lemma profileFloor {v : ℝ} (hv : 0 < v) (eq : equation v=0) :
    3/2*loss v (log 3) ≤ profile v := by
  have r : 3/2 < TripleEntropy.join v := (join_range hv eq).1
  apply le_add_of_nonneg_right
  refine intervalIntegral.integral_nonneg r.le (fun s h => ?_)
  have e : 1 < s := by linarith [h.1]
  have p : 0 < bend s := log_pos
    ((one_lt_div (by linarith : 0 < s-1)).mpr (by linarith))
  exact sub_nonneg.mpr (log_le_sub_one_of_pos (mul_pos hv p))

/-- The straight part alone suffices to prove the strict rate ceiling
needed by the upper capped geometry. -/
theorem ceiling {v : ℝ} (hv : 0 < v) (eq : equation v=0) : v < 9867/10000 := by
  by_contra! h
  have z := (flatLower h).trans (profileFloor hv eq)
  rw [profile_eq hv eq] at z
  have a := log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [log_inv] at a
  have r : v⁻¹ ≤ 10000/9867 := by rw [←one_div,div_le_iff₀ hv];linarith
  have c : log (3/2) ≤ 4055/10000 := by
    rw [log_div (by norm_num) (by norm_num)]
    linarith [log_three_lt_d9,log_two_gt_d9]
  have n : 0 ≤ -log v := neg_nonneg.mpr (log_nonpos hv.le (by linarith [(bracket hv eq).2]))
  have b := mul_le_mul c (show -log v ≤ 10000/9867-1 by linarith) n (by norm_num)
  unfold equation at eq
  have e : area v*log 3 + log (3/2)*log v = 0 := by
    have p := gp0
    field_simp at eq
    linarith
  linarith only [e,b,mul_le_mul z log_three_gt_d9.le (by norm_num) (by linarith)]

theorem leadingSmall {v : ℝ} (hv : 0 < v) (eq : equation v=0) : leadingCost v < 1/400 := by
  obtain ⟨l,u⟩ := bracket hv eq
  rw [leadingCost,← lt_sub_iff_add_lt',div_lt_iff₀ gp0]
  nlinarith [log_le_sub_one_of_pos hv,log_three_lt_d9,
    mul_nonneg (sub_nonneg.mpr log_three_lt_d9.le)
      (show 0 ≤ 1-v by linarith)]

end
end TripleBend
#print axioms TripleBend.ceiling
#print axioms TripleBend.leadingSmall
