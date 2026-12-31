import BendLedger
import AiryRaw
namespace TripleBend
open Real Filter AiryODE
noncomputable section

lemma cubeCompare {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (root3 x)^2 * (root3 x - root3 y) ≤ |y-x| := by
  let a := root3 x
  let b := root3 y
  have p : a^3 = x := root3_pow hx
  have q : b^3 = y := root3_pow hy
  have k : 0 ≤ b := by unfold b root3;positivity
  have j : 0 ≤ a := by unfold a root3;positivity
  change a^2*(a-b) ≤ _
  rcases le_total a b with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h)).trans (abs_nonneg _)
  refine le_trans ?_ (neg_le_abs (y-x))
  linarith only [p,q,mul_nonneg (mul_nonneg k (add_nonneg j k)) (sub_nonneg.mpr h)]

lemma rootScale {d ρ : ℝ} (hd : 0 < d) (hr : 0 < ρ) (c : ℝ) :
    ∀ᶠ T : ℝ in atTop, c ≤ radial T*d*(root3 (ρ*T))^2 := by
  have h : 0 < d*(root3 ρ)^2 := by unfold root3;positivity
  have a := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6)).const_mul_atTop h
  filter_upwards [a.eventually (eventually_ge_atTop c),eventually_gt_atTop (0:ℝ)] with T w t
  refine le_trans w (le_of_eq ?_)
  unfold radial root3
  rw [Real.mul_rpow hr.le t.le,mul_pow,←Real.rpow_mul_natCast t.le,sqrt_eq_rpow]
  norm_num
  rw [show (2:ℝ)/3 = 1/2 + 1/6 by norm_num,Real.rpow_add t]
  have u := rpow_pos_of_pos t ((1:ℝ)/2)
  field_simp

theorem shiftRoot {d ρ c : ℝ} (hd : 0 < d) (hr : 0 < ρ) (hc : 0 ≤ c) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℝ, 0 ≤ k →
      c*root3 ρ*T^((1:ℝ)/3) - c*root3 k ≤ radial T*d*|k-ρ*T| := by
  filter_upwards [rootScale hd hr c,eventually_gt_atTop (0:ℝ)] with T u t
  intro k hk
  have r : root3 (ρ*T) = root3 ρ * T^((1:ℝ)/3) := by
    unfold root3;rw [Real.mul_rpow hr.le t.le];norm_num
  have e := mul_pos (radialPos t) hd
  rw [mul_assoc,←r,←mul_sub]
  rcases le_total (root3 k) (root3 (ρ*T)) with h|h
  · refine (mul_le_mul_of_nonneg_right u (sub_nonneg.mpr h)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (cubeCompare (mul_pos hr t).le hk) e.le
  exact (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr h)).trans (by positivity)

end
end TripleBend
#print axioms TripleBend.shiftRoot
