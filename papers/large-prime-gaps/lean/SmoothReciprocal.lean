import SmoothNear
import Mathlib.Data.Nat.Sqrt

namespace Protected.Moment
open Finset Real
noncomputable section

lemma two_log : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at h
  linarith

theorem recip (q : ℕ) (hq : 2 ≤ q) (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime ∧ p ≤ q) :
    ∑ p ∈ S, (1:ℝ)/p ≤ 4 + 8 * log (2*log q) := by
  induction q using Nat.strong_induction_on generalizing S with
  | h q ih =>
    have q2 : (2:ℝ) ≤ q := by exact_mod_cast hq
    have qlog := two_log.trans (Real.log_le_log (by norm_num) q2)
    have lq : 0 < log q := by linarith
    let m := q.sqrt
    let A := S.filter fun p => p ≤ m
    let B := S.filter fun p => ¬p ≤ m
    have small : (∑ p ∈ A, (1:ℝ)/p) ≤ 8 * log (2*log q) := by
      by_cases h : 2 ≤ m
      · have r := ih m (Nat.sqrt_lt_self (by omega)) h A (fun p hp =>
          ⟨(pr p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
        have h2 : (2:ℝ) ≤ m := by exact_mod_cast h
        have t := two_log.trans (Real.log_le_log (by norm_num) h2)
        have z : (m:ℝ)^2 ≤ q := by
          rw [sq]
          exact_mod_cast Nat.sqrt_le q
        have w := Real.log_le_log (pow_pos (by linarith : (0:ℝ) < m) 2) z
        rw [log_pow,Nat.cast_ofNat] at w
        have cmp := Real.log_le_log (by linarith : 0 < 2 * log m) w
        rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) lq.ne']
        linarith [two_log]
      have e : A = ∅ := eq_empty_of_forall_notMem fun p hp => by
        have lt := (pr p (mem_filter.mp hp).1).1.two_le
        have := (mem_filter.mp hp).2
        omega
      rw [e,sum_empty]
      exact mul_nonneg (by norm_num) (log_nonneg (by linarith))
    have large : (∑ p ∈ B, (1:ℝ)/p) ≤ 4 := by
      have h := prime_log q (by omega) B (fun _ hp => pr _ (mem_filter.mp hp).1)
      apply le_of_mul_le_mul_left _ lq
      rw [mul_sum]
      refine le_trans (b := 2 * ∑ p ∈ B, log p / p) ?_ (by linarith)
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have e := lt_of_not_ge (mem_filter.mp hp).2
      have z : (q:ℝ) < p*p := by exact_mod_cast Nat.sqrt_lt.mp e
      have u := Real.log_le_log (by linarith : (0:ℝ) < q) z.le
      have pn : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pr p (mem_filter.mp hp).1).1.ne_zero
      rw [Real.log_mul pn pn] at u
      rw [← mul_div_assoc,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [←sum_filter_add_sum_filter_not S (fun p => p ≤ m),add_comm]
    exact add_le_add large small

#print axioms recip
end
end Protected.Moment
