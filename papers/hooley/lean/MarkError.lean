import PrimeMarks

/-! An error dominated by the discrepancy times any fixed power of log is
negligible at the corresponding degree. First application to a single mark. -/
open Filter Topology Finset ArithmeticFunction
noncomputable section
namespace PrimeLogs
open DivisorMean

def err (k : ℕ) : AF :=
  ⟨fun n => Real.log n ^ k * excess n, by simp⟩

lemma err_nn (k : ℕ) : NN (err k) :=
  fun n => mul_nonneg (pow_nonneg (Real.log_natCast_nonneg n) _) (excess_nn n)

theorem err_mean (k : ℕ) : Mean (err k) (4+k) 0 := by
  induction k with
  | zero =>
    have e : err 0 = excess := by ext n; simp [err]
    rw [e]
    exact excess_mean
  | succ k ih =>
    have e : err (k+1) = D (err k) := by
      ext n
      rw [D_apply]
      change Real.log n ^ (k+1) * excess n = Real.log n * (Real.log n ^ k * excess n)
      rw [pow_succ',mul_assoc]
    rw [e]
    exact ih.der (err_nn _)

theorem Mean.compare {f g E : AF} {d : ℕ} {a : ℝ}
    (hg : Mean g d a) (he : Mean E d 0) (h : ∀ n, |f n - g n| ≤ E n) : Mean f d a := by
  unfold Mean at hg he ⊢
  have lo := hg.sub he
  have hi := hg.add he
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hx0 := zero_lt_one.trans hx
    have hl := Real.log_pos hx
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [summ,summ,summ, ← sum_sub_distrib]
    exact sum_le_sum fun n _ => by linarith [(abs_le.mp (h n)).1]
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [summ,summ,summ, ← sum_add_distrib]
  exact sum_le_sum fun n _ => by linarith [(abs_le.mp (h n)).2]

theorem Mean.compare_excess {f g : AF} {a : ℝ} {k : ℕ} (hg : Mean g (4+k) a) (C : ℝ)
    (h : ∀ n, |f n - g n| ≤ C * (Real.log n ^ k * excess n)) : Mean f (4+k) a := by
  have t := (err_mean k).scale C
  rw [mul_zero] at t
  exact hg.compare t h

theorem first_abs (n : ℕ) : |F [1] n - D T n| ≤ 9 * excess n := by
  have eh : F [1] n = ∑ p ∈ n.primeFactors, head n p := by
    simp only [F_apply,mark_cons,mark_nil,mul_one,P,pow_one,head,← Finset.sum_mul]
    exact mul_comm _ _
  rw [eh,D_apply,group_log,excess_sum,Finset.sum_mul,← sum_sub_distrib,Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun p hp => ?_
  rw [mul_assoc]
  change |head n p - (n.factorization p:ℝ)*head n p| ≤ _
  have he : (1:ℝ) ≤ n.factorization p := by exact_mod_cast exp_pos hp
  rw [abs_of_nonpos (sub_nonpos.mpr (le_mul_of_one_le_left (head_nn _ _) he))]
  rcases (exp_pos hp).eq_or_lt with h|h
  · rw [← h,Nat.cast_one,one_mul,sub_self,neg_zero]
    exact mul_nonneg (by norm_num) (gap_nn hp)
  linarith only [repeated_charge hp h, head_nn n p]

theorem first_mean : Mean (F [1]) 4 (1/Real.pi^2) := by
  have e := excess_mean.scale 9
  rw [mul_zero] at e
  exact (T_mean.der T_nn).compare e first_abs

#print axioms Mean.compare_excess
#print axioms first_abs
#print axioms first_mean

end PrimeLogs
