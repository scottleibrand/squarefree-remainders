import GammaCut
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
namespace Tangent
open Real MeasureTheory
noncomputable section

theorem profilePeak {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    exp (-x) * x^n ≤ ((n:ℝ) / exp 1)^n := by
  have p : (0:ℝ) < n := by positivity
  have e : x ≤ n * exp (x/n-1) := by
    rw [mul_comm,←div_le_iff₀ p]
    linarith [add_one_le_exp (x/n-1)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx e n) (exp_pos (-x)).le).trans_eq
  rw [mul_pow,←exp_nat_mul,mul_left_comm,←exp_add,div_pow,←exp_nat_mul,
    show -x + n*(x/n-1) = -(n*1) by field_simp;ring,exp_neg,div_eq_mul_inv]

theorem peak {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    exp (-x) * x^n ≤ (Nat.factorial n : ℝ) / √(n+1:ℝ) := by
  by_cases h : n = 0
  · simp [h,exp_le_one_iff, hx]
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  apply (profilePeak hx h).trans
  rw [le_div_iff₀ (by positivity),mul_comm]
  have e : (n:ℝ)+1 ≤ 2*π*n := by nlinarith [Real.pi_gt_three]
  exact (mul_le_mul_of_nonneg_right (sqrt_le_sqrt e) (by positivity)).trans
    (Stirling.le_factorial_stirling n)

theorem gammaPeak {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (n : ℕ) :
    r^(n+1) * (x^n / (Nat.factorial n:ℝ)) * exp (-r*x) ≤ r / √(n+1:ℝ) := by
  have p := peak (mul_nonneg hr.le hx) n
  rw [mul_pow,←neg_mul] at p
  have k := mul_le_mul_of_nonneg_left p (show (0:ℝ) ≤ r / Nat.factorial n by positivity)
  convert k using 1
  · rw [pow_succ];ring
  · field_simp

end
end Tangent
#print axioms Tangent.gammaPeak
