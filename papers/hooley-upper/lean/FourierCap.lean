import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

open Real
namespace FourierCap

noncomputable def P (z : ℝ) := 2/3 + 7/18*z - 1/18*(2*z^2-1)

lemma major (x : ℝ) (l : 0 ≤ x) (h : x ≤ 1) : x ≤ P (2*x^2-1) := by
  unfold P
  linarith only [show 0 ≤ (1-x)*(x+2)*(2*x-1)^2/9 from by
    have := sub_nonneg.mpr h
    positivity]

lemma cosine (t : ℝ) : |cos (t/2)| ≤ P (cos t) := by
  have e : 2*|cos (t/2)|^2-1 = cos t := by
    rw [sq_abs,← cos_two_mul,show 2*(t/2)=t by ring]
  exact e ▸ major |cos (t/2)| (abs_nonneg _) (abs_cos_le_one _)

lemma pair (t u : ℝ) : |cos (t/2)| * |cos (u/2)| ≤ P (cos t) * P (cos u) :=
  mul_le_mul (cosine t) (cosine u) (abs_nonneg _) ((abs_nonneg _).trans (cosine t))

lemma angular_term {x : ℝ} (h : 1 ≤ x) :
    (25/81)/(x*(x-25/81)) ≤ (25/56)*(1/x^2) := by
  have xp : 0 < x := by linarith
  have yp : 0 < x-25/81 := by linarith
  field_simp
  rw [div_le_iff₀ (by linarith : 0 < 81*x-25)]
  linarith

lemma dyadic : (2:ℝ) ^ ((38:ℝ)/81) < 1.39 := by
  apply lt_of_pow_lt_pow_left₀ 81 (by norm_num)
  rw [← Real.rpow_mul_natCast (by norm_num),show (38:ℝ)/81*↑(81:ℕ)=38 by norm_num,
      show (38:ℝ)=↑(38:ℕ) by norm_num,Real.rpow_natCast]
  norm_num

lemma cap {c : ℝ}
    (h : c*π^4 ≤ 12*(1/2+2^((38:ℝ)/81)*(33/2+9/2*(25/56)*(π^2/6)))) :
    c < 3.46 := by
  have lo : (3.14159:ℝ)^4 ≤ π^4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [pi_gt_d20]) _
  have hi : π^2 ≤ (3.14160:ℝ)^2 :=
    pow_le_pow_left₀ pi_pos.le (by linarith [pi_lt_d20]) _
  have z := mul_le_mul_of_nonneg_right dyadic.le
    (show 0 ≤ 33/2+9/2*(25/56)*(π^2/6) by positivity)
  by_contra! he
  linarith only [h,z,hi,mul_le_mul he lo (by norm_num) (by linarith)]

#print axioms pair
#print axioms angular_term
#print axioms dyadic
#print axioms cap
end FourierCap
