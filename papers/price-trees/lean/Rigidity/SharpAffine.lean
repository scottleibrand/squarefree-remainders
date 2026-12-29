import Rigidity.SharpFactor

/-! A single rational test law gives a lower supporting line for the whole
ray, so no numerical differentiation or floating point is required. -/
namespace Rigidity
open Real
noncomputable section

def sharpSaving (m r : ℝ) :=
  r * (log (2 + exp (m/r)) - 1) - (log (2 + exp m) - 1)

def sharpSlope (p : ℝ) :=
  p * log (1/(2*p)) + (1-p)*log (1/(1-p)) + log 2 - 1

theorem sharp_support {p : ℝ} (hp : 0 < p) (hp' : p < 1) (x : ℝ) :
    sharpSlope p + p*x ≤ log (2+exp x) - 1 := by
  have hq := sub_pos.mpr hp'
  have h₁ := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < exp x / (p * (2+exp x)) by positivity)) hp.le
  have h₂ := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < 2 / ((1-p) * (2+exp x)) by positivity)) hq.le
  rw [log_div (by positivity) (by positivity),log_exp,log_mul hp.ne' (by positivity)] at h₁
  rw [log_div (by positivity) (by positivity),log_mul hq.ne' (by positivity)] at h₂
  have he : p * (exp x / (p * (2+exp x)) - 1) +
      (1-p)*(2 / ((1-p)*(2+exp x)) - 1) = 0 := by
    field_simp
    ring
  rw [sharpSlope,one_div,log_inv,log_mul (by norm_num) hp.ne',one_div,log_inv]
  linarith

theorem sharp_affine {p r : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r) (m : ℝ) :
    sharpSlope p * r + (1+p*m-log (2+exp m)) ≤ sharpSaving m r := by
  have h := mul_le_mul_of_nonneg_left (sharp_support hp hp' (m/r)) hr.le
  rw [mul_add,←mul_assoc,mul_comm r p,mul_assoc,mul_div_cancel₀ _ hr.ne'] at h
  unfold sharpSaving
  linarith

end
end Rigidity
