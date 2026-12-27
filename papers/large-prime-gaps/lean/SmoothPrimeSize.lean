import SmoothFinish
import Mathlib.NumberTheory.Chebyshev

/-! Only a Chebyshev lower bound on prime counting is needed. -/
namespace Protected.Plant
open Finset Real Filter
noncomputable section

theorem primes (x : ℝ) (lx : 1 ≤ log x) (hx : 2 < x) {k : ℕ}
    (large : 4*((k:ℝ)+3)*log x ≤ x) : (P k:ℝ) ≤ x := by
  have t := Chebyshev.pi_ge' (x := x) (by linarith)
  have a : log (x+2) ≤ 2+log x := by
    have g := log_le_log (by linarith : 0 < x+2) (by linarith : x+2 ≤ 3*x)
    rw [log_mul (by norm_num) (by linarith : x ≠ 0)] at g
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have lt : (k:ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    refine lt_of_lt_of_le ?_ t
    rw [lt_div_iff₀ (by linarith : 0 < log x)]
    linarith [mul_le_mul_of_nonneg_left Moment.two_log (by linarith : 0 ≤ x-1)]
  have e : k < Nat.count Nat.Prime (⌊x⌋₊+1) := Nat.cast_lt.mp lt
  exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count e))).trans
    (Nat.floor_le (by linarith))

theorem below {D c : ℝ} (pd : 0 < D) (hc : 1 < c) :
    ∀ᶠ y : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ D*log y →
      (P k:ℝ) ≤ exp (c*log (log y)) := by
  have pc : 0 < c := by linarith
  have u := Moment.suppress c⁻¹ (inv_lt_one_of_one_lt₀ hc) (4*(D+3))
  have t := Moment.ll.const_mul_atTop pc
  filter_upwards [t.eventually u,Moment.ll.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 2] with y s z hy
  intro k g
  have yp : 1 < (y:ℝ) := Nat.one_lt_cast.mpr hy
  have yy := log_pos yp
  have v : 2 ≤ c * log (log y) := by nlinarith
  have big : 2 < exp (c*log (log y)) := by linarith [add_one_le_exp (c*log (log y))]
  apply primes _ (by rw [log_exp];linarith) big
  change exp (c⁻¹ * (c*log (log y))) * (4 * (D+3) * (c*log (log y))^2) ≤ _ at s
  rw [inv_mul_cancel_left₀ pc.ne',exp_log yy] at s
  rw [log_exp]
  have one : 1 ≤ log y := by linarith [log_le_sub_one_of_pos yy]
  have a : (k:ℝ)+3 ≤ (D+3)*log y := by linarith
  have b : c*log (log y) ≤ (c*log (log y))^2 := by nlinarith
  have m := mul_le_mul a b (by linarith) (by positivity)
  linarith

lemma base_pos (k : ℕ) : 0 < base k := prod_pos fun i _ => (prime i).pos

theorem bill (k : ℕ) : log (base k) ≤ (k:ℝ) * log (P k) := by
  rw [base,Nat.cast_prod,Real.log_prod (fun i _ => (Nat.cast_pos.mpr (prime i).pos).ne')]
  have g : (k:ℝ)*log (P k) = ∑ _ ∈ range k, log (P k) := by simp
  rw [g]
  exact sum_le_sum fun i hi => log_le_log (Nat.cast_pos.mpr (prime i).pos)
    (Nat.cast_le.mpr (strict (mem_range.mp hi)).le)

#print axioms below
#print axioms bill
end
end Protected.Plant
