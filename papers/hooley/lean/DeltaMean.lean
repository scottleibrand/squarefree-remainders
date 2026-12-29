import DeltaMarker
import DeltaReciprocal

/-! The mean estimate, uniform over the family of test functions.
A single logarithmic comparison suffices at the lower end too. -/
noncomputable section
open Finset Real
namespace DeltaOrder

variable {f : ArithmeticFunction ℝ}

private lemma one_exponent (hf : Admissible f) (x m k : ℕ) :
    (∑ p ∈ (bound x m k).primesLE,
      f m * (((k:ℝ)+1)*((k:ℝ)+2)^2) * log p) ≤
      f m / (m:ℝ) * (log 4 * x) * (((k:ℝ)+1)*((k:ℝ)+2)^2 / 2^k) := by
  rw [← mul_sum,← Chebyshev.theta_eq_sum_primesLE_log]
  have a := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (bound x m k) (α:=ℝ))
  have b : (↑(bound x m k):ℝ) ≤ (x:ℝ)/((m:ℝ)*2^k) := by
    simpa only [bound,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (Nat.cast_div_le (m:=x) (n:=m*2^k) (α:=ℝ))
  have c := a.trans (mul_le_mul_of_nonneg_left b (log_nonneg (by norm_num)))
  have := hf.nn m
  refine (mul_le_mul_of_nonneg_left c (by positivity)).trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem log_mean (hf : Admissible f) (x : ℕ) :
    (∑ n ∈ Icc 1 x, f n * log n) ≤
      (∑ m ∈ Icc 1 x, f m / (m:ℝ)) * (log 4 * x) * 80 := by
  refine (mark_sum hf x).trans ?_
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun m _ => ?_
  refine (sum_le_sum (s:=range x) (fun k _ => one_exponent hf x m k)).trans ?_
  rw [← mul_sum]
  have := hf.nn m
  exact mul_le_mul_of_nonneg_left (cubic_sum x)
    (mul_nonneg (by positivity) (mul_nonneg (log_nonneg (by norm_num)) (by positivity)))

def logCost := 80*log 4 + 1

theorem logCost_pos : 0 < logCost := by
  have := log_pos (by norm_num : (1:ℝ) < 4)
  unfold logCost
  positivity

lemma remove_reciprocal (hf : Admissible f) {x : ℕ} (hx : 0 < x) :
    (∑ n ∈ Icc 1 x, f n) * log x ≤
      logCost * x * (∑ n ∈ Icc 1 x, f n / (n:ℝ)) := by
  have e (n : ℕ) (hn : n ∈ Icc 1 x) :
      f n * log x ≤ f n * log n + f n / (n:ℝ) * x := by
    have hp : 0 < n := (mem_Icc.mp hn).1
    have h := log_le_sub_one_of_pos (show (0:ℝ) < x / (n:ℝ) by positivity)
    rw [log_div (by positivity) (by positivity)] at h
    have h' : log x ≤ log n + (x:ℝ)/n := by linarith
    refine (mul_le_mul_of_nonneg_left h' (hf.nn n)).trans_eq ?_
    ring
  rw [sum_mul]
  refine (sum_le_sum e).trans ?_
  rw [sum_add_distrib,← sum_mul]
  refine (add_le_add (log_mean hf x) le_rfl).trans_eq ?_
  unfold logCost
  ring

theorem upper_mean (hf : Admissible f) {x : ℕ} (hx : 0 < log x) :
    (∑ n ∈ Icc 1 x, f n) ≤
      (logCost * exp 72) * (x/log x) *
        exp (∑ p ∈ x.primesLE, f p / (p:ℝ)) := by
  have xp : 0 < x := by
    have : (1:ℝ) < x := (log_pos_iff (Nat.cast_nonneg x)).mp hx
    exact_mod_cast zero_lt_one.trans this
  have h := (remove_reciprocal hf xp).trans
    (mul_le_mul_of_nonneg_left (reciprocal_bound hf x)
      (mul_nonneg logCost_pos.le (Nat.cast_nonneg x)))
  rw [exp_add] at h
  refine (le_div_iff₀ hx).mpr h |>.trans_eq ?_
  ring

#print axioms upper_mean
end DeltaOrder
