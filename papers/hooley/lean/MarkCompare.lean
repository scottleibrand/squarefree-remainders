import MarkExpansion

/-! Uniform pointwise comparison of the actual and expanded mixed marks.
The constant is independent of both the length and the degree of the list. -/
open Finset ArithmeticFunction
noncomputable section
namespace PrimeLogs
open DivisorMean

lemma log_dvd_le {n a : ℕ} (hn : n ≠ 0) (h : a ∣ n) : Real.log a ≤ Real.log n := by
  have ha : 0 < a := Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hn)
  exact Real.log_le_log (by exact_mod_cast ha)
    (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)

lemma term_bound {n a : ℕ} (hn : n ≠ 0) (h : a ∣ n) (k : ℕ)
    {J : List ℕ} (hJ : Positive J) :
    term n a k J [] ≤ Real.log n ^ (k+J.sum) * T (n/a) := by
  have e := Nat.mul_div_cancel' h
  have hj := mark_bound (shifted_nn a (n/a)) (Real.log_natCast_nonneg n)
    (fun _ => shifted_bound hn e) hJ
  have hk := pow_le_pow_left₀ (Real.log_natCast_nonneg a) (log_dvd_le hn h) k
  rw [term,mark_nil,mul_one,pow_add,mul_right_comm (Real.log a ^ k)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hk hj (mark_nn (shifted_nn _ _) _)
      (pow_nonneg (Real.log_natCast_nonneg n) k)) (T_nn _)

theorem charge_bound {n p : ℕ} (h : p ∈ n.primeFactors) (k : ℕ)
    {J : List ℕ} (hJ : Positive J) : charge n p k J ≤ Real.log n ^ (k+J.sum) * mass n p := by
  obtain ⟨hp,_,hn⟩ := Nat.mem_primeFactors.mp h
  rw [charge,mass,mul_left_comm _ (4:ℝ),mul_left_comm _ (Real.log p)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hd := (hp.pow_dvd_iff_le_factorization hn).mpr (mem_range.mp hi : i+1 ≤ _)
  exact mul_le_mul_of_nonneg_left (term_bound hn hd k hJ) (Real.log_natCast_nonneg p)

lemma actual_bound {n p : ℕ} (h : p ∈ n.primeFactors) (k : ℕ)
    {J : List ℕ} (hJ : Positive J) : actual n p k J ≤ Real.log n ^ (k+J.sum) * head n p := by
  obtain ⟨_,hd,hn⟩ := Nat.mem_primeFactors.mp h
  have hj := mark_bound (P_nn n) (Real.log_natCast_nonneg n) (fun _ => P_bound n) hJ
  have hk := pow_le_pow_left₀ (Real.log_natCast_nonneg p) (log_dvd_le hn hd) k
  rw [actual,pow_add]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hk hj (mark_nn (P_nn _) _) (pow_nonneg (Real.log_natCast_nonneg n) k))
    (head_nn _ _)

theorem charge_compare {n p : ℕ} (h : p ∈ n.primeFactors) (k : ℕ)
    {J : List ℕ} (hJ : Positive J) :
    |actual n p k J - charge n p k J| ≤ 19 * (Real.log n ^ (k+J.sum) * gap n p) := by
  rcases (exp_pos h).eq_or_lt with he|he
  · rw [charge_simple h he.symm,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg n) _)
      (gap_nn h))
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (actual_nn _ _ _ _),abs_of_nonneg (charge_nn _ _ _ _)]
  apply (add_le_add (actual_bound h k hJ) (charge_bound h k hJ)).trans
  rw [add_comm,← mul_add,mul_left_comm (19:ℝ)]
  exact mul_le_mul_of_nonneg_left (repeated_bound h he) (pow_nonneg (Real.log_natCast_nonneg _) _)

theorem expansion_bound (n k : ℕ) {J : List ℕ} (hJ : Positive J) :
    |F ((k+1)::J) n - ((4:ℝ) • expand k J []) n| ≤
      19 * (Real.log n ^ (k+J.sum) * excess n) := by
  rw [actual_sum,charge_sum,← sum_sub_distrib,excess_sum,
    Finset.mul_sum,Finset.mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ hp => charge_compare hp k hJ)

theorem recover_mark {k : ℕ} {J : List ℕ} (hJ : Positive J) {b : ℝ}
    (h : Mean (expand k J []) (4+(k+J.sum)) b) :
    Mean (F ((k+1)::J)) (3+((k+1)::J).sum) (4*b) := by
  rw [List.sum_cons,show 3+(k+1+J.sum) = 4+(k+J.sum) by omega]
  exact (h.scale 4).compare_excess 19 (fun n => expansion_bound n k hJ)

#print axioms charge_compare
#print axioms expansion_bound
#print axioms recover_mark

end PrimeLogs
