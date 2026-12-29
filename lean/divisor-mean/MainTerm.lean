import DivisorAsymptotic
import Mathlib.NumberTheory.ZetaValues
open Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section
namespace DivisorMean

lemma mobius_eval :
    (∑' k : ℕ, M k / (k:ℝ)^2) = 6 / Real.pi^2 := by
  have a : LSeries 1 2 = Complex.ofReal (Real.pi^2 / 6) := by
    rw [← hasSum_zeta_two.tsum_eq,Complex.ofReal_tsum]
    unfold LSeries
    apply tsum_congr
    intro n
    rw [LSeries.term_of_ne_zero' (by norm_num : (2 : ℂ) ≠ 0)]
    simp [Complex.cpow_ofNat]
  have b : LSeries (fun n => (↑(μ n) : ℂ)) 2 =
      (↑(∑' k : ℕ, M k / (k:ℝ)^2) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold LSeries
    apply tsum_congr
    intro n
    rw [LSeries.term_of_ne_zero' (by norm_num : (2 : ℂ) ≠ 0)]
    simp [M,intCoe_apply,Complex.cpow_ofNat]
  have eq := LSeries_one_mul_Lseries_moebius (s := 2) (by norm_num)
  rw [a,b] at eq
  have eqR : Real.pi^2 / 6 * (∑' k : ℕ, M k / (k:ℝ)^2) = 1 := by exact_mod_cast eq
  field_simp
  linarith

/-- The real-cutoff second moment of the ordinary divisor count. -/
theorem squared_divisor_limit :
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card:ℝ)^2) /
      (x*(Real.log x)^3)) atTop (𝓝 (1/Real.pi^2)) := by
  have t := T_limit_series
  rw [mobius_eval,show 6/Real.pi^2*((1:ℝ)/6) = 1/Real.pi^2 by ring] at t
  simpa only [summ,T_eq] using t

end DivisorMean
