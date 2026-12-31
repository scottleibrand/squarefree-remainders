import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace StefOrder
open Real Set

theorem chord {r d q : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 3) (hd : 0 ≤ d) :
    exp (q-d*log r) ≤ exp (q-d*log 3) +
      (exp q - exp (q-d*log 3)) * (3-r)/2 := by
  let u := (3-r)/2
  let v := (r-1)/2
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have huv : u+v=1 := by unfold u v; ring
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Ioi 0 by norm_num)
    (show (3:ℝ) ∈ Ioi 0 by norm_num) hu hv huv
  have he := convexOn_exp.2 (mem_univ q) (mem_univ (q-d*log 3)) hu hv huv
  simp only [smul_eq_mul,log_one,mul_zero,zero_add] at hc he
  rw [show u*1+v*3=r by unfold u v;ring] at hc
  have h : q-d*log r ≤ u*q+v*(q-d*log 3) := by
    nlinarith [mul_le_mul_of_nonneg_left hc hd, congrArg (fun z : ℝ => z*q) huv]
  apply ((exp_le_exp.mpr h).trans he).trans
  unfold u v
  exact le_of_eq (by ring)

theorem parameters (g : ℝ) (hg : g=log 3) :
    9/10 ≤ 1/g ∧ 1/g ≤ 1 ∧ 1/1000 < log g / g ∧ log g / g < 1 ∧
    exp (2/1000*g) ≤ 1003/1000 ∧
    exp (2/1000*g - (log g/g + 2/1000)*log 3) = 1/g ∧
    0 < 1-1/g-log g/g := by
  have lo : 109/100 < g := by linarith [Real.log_three_gt_d9]
  have hi : g < 11/10 := by linarith [Real.log_three_lt_d9]
  have gp : 0 < g := by linarith
  have lt := log_lt_sub_one_of_pos gp (by linarith)
  have aux := log_le_sub_one_of_pos (inv_pos.mpr gp)
  rw [log_inv, ← one_div] at aux
  have il : 1/g < 93/100 := by rw [div_lt_iff₀ gp]; linarith
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [le_div_iff₀ gp]; linarith
  · linarith
  · rw [lt_div_iff₀ gp]; linarith
  · rw [div_lt_iff₀ gp]; linarith
  · let t := 2/1000*g
    have p := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
    rw [← exp_add, neg_add_cancel,exp_zero] at p
    have z : 0 < 1-t := by unfold t; linarith
    change exp t ≤ _
    apply le_of_mul_le_mul_left _ z
    have ub : t < 23/10000 := by unfold t; linarith
    linarith
  · rw [← hg, show 2/1000*g - (log g/g + 2/1000)*g = -log g by
        field_simp;ring, exp_neg, exp_log gp,one_div]
  · rw [sub_pos, div_lt_iff₀ gp,sub_mul,div_mul_cancel₀ _ gp.ne']
    linarith
end StefOrder
#print axioms StefOrder.chord
#print axioms StefOrder.parameters
