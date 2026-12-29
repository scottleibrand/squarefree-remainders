import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Rational enclosure for the explicit lower bound. The right endpoint is
an upper bound on that expression only, never on the unknown coefficient. -/
open Real
namespace CenterWindow

private theorem log_interval :
    0.693147180559 < log 2 ∧ log 2 < 0.693147180561 := by
  have h := Real.abs_log_sub_add_sum_range_le (show |(2⁻¹ : ℝ)| < 1 by norm_num) 42
  norm_num1 at h
  rw [one_div (2 : ℝ), log_inv] at h
  constructor <;> linarith [abs_le.mp h]

theorem decimal_bound :
    0.37672738274 < 3 / (π^2 * (3/2 - log 2)) ∧
    3 / (π^2 * (3/2 - log 2)) < 0.37672738275 := by
  obtain ⟨hl,hu⟩ := log_interval
  have h : 0 < 3/2 - log 2 := by linarith
  have hp : 0 < π^2 * (3/2 - log 2) := by positivity
  have lo := mul_le_mul (pow_le_pow_left₀ (by norm_num) pi_gt_d20.le 2)
    (sub_le_sub_left hu.le (3/2)) (by norm_num) (sq_nonneg π)
  have hi := mul_le_mul (pow_le_pow_left₀ pi_pos.le pi_lt_d20.le 2)
    (sub_le_sub_left hl.le (3/2)) h.le (sq_nonneg _)
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith only [lo,hi]

#print axioms decimal_bound
end CenterWindow
