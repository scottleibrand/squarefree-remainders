import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace StefLower
open Finset Real

/-- Shifting a Poisson mass at the marked bin. -/
theorem shiftMass (b : ℝ) (k : ℕ) :
    ((k+1 : ℕ) : ℝ) * (exp (-b)*b^(k+1)/(Nat.factorial (k+1) : ℝ)) =
      b * (exp (-b)*b^k/(Nat.factorial k : ℝ)) := by
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  have h : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  field_simp

/-- Removing one arrival moves every subsequent prefix down. -/
theorem shiftedBarrier (S : ℕ → ℝ) (g : ℝ) (hg : 0 < g) (j n : ℕ)
    (hj : j ≤ n)
    (cap : ∀ i ≤ n, S i + (if j ≤ i then g else 0) ≤ 0)
    (last : -g < S n + (if j ≤ n then g else 0)) :
    (∀ i ≤ n, S i ≤ 0) ∧ -2*g < S n ∧ S n ≤ -g := by
  have e := cap n le_rfl
  simp only [hj, ↓reduceIte] at last e
  refine ⟨?_, by linarith, by linarith⟩
  intro i hi
  have h := cap i hi
  split at h <;> linarith

theorem logBudget (J : ℝ) (n : ℕ) (C : ℕ → ℝ) (K : ℝ)
    (budget : ∑ j ∈ range (n+1), exp ((j:ℝ)-n)*C j ≤ K) :
    ∑ j ∈ range (n+1), exp (J+j)*C j ≤ exp (J+n)*K := by
  apply le_trans _ (mul_le_mul_of_nonneg_left budget (exp_pos _).le)
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc, ← exp_add, show J+(n:ℝ)+((i:ℝ)-n) = J+i by ring]
end StefLower
#print axioms StefLower.shiftMass
#print axioms StefLower.shiftedBarrier
#print axioms StefLower.logBudget
