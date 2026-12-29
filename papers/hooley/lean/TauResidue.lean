import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ZetaValues

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section
namespace DivisorMean

/-- Real form of the Möbius L-series identity at two. -/
theorem moebius_two :
    (∑' d : ℕ, (μ d : ℝ) / (d : ℝ)^2) = 6 / Real.pi^2 := by
  have eq (f : ℕ → ℝ) :
      LSeries (fun n => (f n : ℂ)) 2 = ((∑' d : ℕ, f d / (d : ℝ)^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro d
    by_cases h : d = 0
    · simp [LSeries.term_def,h]
    rw [LSeries.term_of_ne_zero h,Complex.cpow_ofNat]
    push_cast
    rfl
  have a := eq (fun _ => 1)
  rw [hasSum_zeta_two.tsum_eq] at a
  have b := LSeries_one_mul_Lseries_moebius (s:=2) (by norm_num)
  simp only [Complex.ofReal_one, show (fun _ : ℕ => (1 : ℂ)) = 1 from rfl] at a
  have c := eq (fun n => μ n)
  simp only [Complex.ofReal_intCast] at c
  rw [a,c] at b
  have h := Complex.ofReal_injective (by
    rw [Complex.ofReal_mul,Complex.ofReal_one]
    exact b : ((Real.pi^2 / 6 * (∑' d : ℕ, (μ d : ℝ) / (d : ℝ)^2) : ℝ) : ℂ) =
      ((1 : ℝ) : ℂ))
  apply (eq_div_iff (by positivity : Real.pi^2 ≠ 0)).mpr
  linarith

#print axioms moebius_two

end DivisorMean
