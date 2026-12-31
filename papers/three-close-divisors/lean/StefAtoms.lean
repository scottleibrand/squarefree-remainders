import StefWalk
import Mathlib.Analysis.SpecialFunctions.Stirling
namespace StefWalk
open Real Stirling

private theorem atom_index {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    mass b k * √((k:ℝ)+1) ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk,mass,hb]
  have hp : (0:ℝ) < k := by positivity
  have cmp : b / exp (b/k) ≤ (k:ℝ) / exp 1 := by
    have hh : b/k ≤ exp (b/k) / exp 1 := by
      rw [← exp_sub]
      linarith [add_one_le_exp (b/k-1)]
    rw [div_le_div_iff₀ hp (by positivity)] at hh
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have pow := pow_le_pow_left₀ (by positivity) cmp k
  rw [div_pow,← exp_nat_mul,mul_div_cancel₀ _ hp.ne'] at pow
  have hi : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have sq : √((k:ℝ)+1) ≤ √(2*π*k) := by
    apply Real.sqrt_le_sqrt
    nlinarith [Real.two_le_pi]
  unfold mass
  rw [exp_neg,inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,mul_comm]
  exact (mul_le_mul sq pow (by positivity) (by positivity)).trans (le_factorial_stirling k)

theorem atom_upper {b : ℝ} (hb : 0 ≤ b) (k : ℕ) : mass b k * √b ≤ 1 := by
  have pm : ∀ i, 0 ≤ mass b i := by intro i; unfold mass; positivity
  by_cases h : b ≤ (k:ℝ)+1
  · exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (pm k)).trans (atom_index hb k)
  have h' : (k:ℝ)+1 < b := lt_of_not_ge h
  have hs : 0 < √b := Real.sqrt_pos_of_pos (by linarith)
  apply le_of_mul_le_mul_right _ hs
  rw [mul_assoc,Real.mul_self_sqrt hb,one_mul,mul_comm]
  have eq : b * mass b k = ((k+1:ℕ):ℝ) * mass b (k+1) := (StefLower.shiftMass b k).symm
  rw [eq,Nat.cast_succ,mul_comm]
  have hh : mass b (k+1) * √((k:ℝ)+1) ≤ 1 := by
    apply le_trans _ (atom_index hb (k+1))
    apply mul_le_mul_of_nonneg_left _ (pm _)
    apply sqrt_le_sqrt
    push_cast
    linarith
  have hw := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg ((k:ℝ)+1))
  rw [mul_assoc,Real.mul_self_sqrt (by positivity),one_mul] at hw
  exact hw.trans (sqrt_le_sqrt h'.le)
end StefWalk
#print axioms StefWalk.atom_upper

namespace StefWalk
open Real Stirling
theorem atom_lower {b : ℝ} {k : ℕ} (hk : 0 < k) (lo : (k:ℝ) ≤ b)
    (hi : b ≤ (k:ℝ)+1) : exp (-2) ≤ mass b k * √(k:ℝ) := by
  have hp : (0:ℝ) < k := by positivity
  have seq : stirlingSeq k ≤ stirlingSeq 1 := by
    cases k with
    | zero => simp at hk
    | succ n => exact stirlingSeq'_antitone (Nat.zero_le n)
  rw [stirlingSeq_one,stirlingSeq,div_le_iff₀ (by positivity),Real.sqrt_mul (by norm_num),
      div_pow,← exp_nat_mul,mul_one] at seq
  have fac : (k.factorial:ℝ) ≤ exp (1-(k:ℝ)) * (k:ℝ)^k * √(k:ℝ) := by
    apply seq.trans
    rw [exp_sub]
    apply le_of_eq
    field_simp
  unfold mass
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left fac (exp_pos _).le)
  rw [← mul_assoc,← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (exp_le_exp.mpr (by linarith))
    (pow_le_pow_left₀ hp.le lo k) (by positivity) (by positivity)) (sqrt_nonneg _)
end StefWalk
#print axioms StefWalk.atom_lower
