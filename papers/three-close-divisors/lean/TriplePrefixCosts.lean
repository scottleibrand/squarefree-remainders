import TripleAllowance
namespace TripleCount
open Real Finset TripleEntropy
noncomputable section

/-- The initial segment ends before twice the support cutoff. Its extension
budget is already paid for by the capped collision sum. -/
lemma fanBelow {i K : ℕ} (hi : i ≤ 2*K) (u : ℝ) : fanTerm K i u ≤ overlapTerm K i u := by
  have b : (3:ℝ)^i * exp (-(log (3/2)*K)) ≤ capped i K := by
    rw [show (3:ℝ)^i=(2+1)^i by norm_num,add_pow,sum_mul]
    refine sum_le_sum fun j hj => ?_
    have h : j ≤ 2*K := le_trans (Nat.le_of_lt_succ (mem_range.mp hj)) hi
    have z : -(K:ℝ) ≤ K-j := by
      linarith [show (j:ℝ) ≤ 2*K by exact_mod_cast h]
    have a : exp (-(log (3/2)*K)) ≤ min 1 (exp (log (3/2)*((K:ℝ)-j))) := by
      apply le_min (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg cpos.le (Nat.cast_nonneg K))))
      rw [exp_le_exp,←mul_neg]
      exact mul_le_mul_of_nonneg_left z cpos.le
    rw [one_pow,mul_one,term,words,mul_comm ((2:ℝ)^j)]
    exact mul_le_mul_of_nonneg_left a (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right b (exp_pos (-u)).le)
  rw [fanTerm,←exp_log (by norm_num : 0 < (3:ℝ)),log_exp,←exp_nat_mul,←exp_add,←exp_add]
  congr 1
  ring

theorem fanPrefix {K r : ℕ} (h : r ≤ 2*K) (x : Times r) :
    clockSum x (fanTerm K) ≤ clockSum x (overlapTerm K) :=
  sum_le_sum fun i hi => fanBelow ((show i+1 ≤ r from mem_range.mp hi).trans h) _

theorem sizePrefix {r k : ℕ} {t a D B : ℝ} (x : Times r) (y : Times k)
    (pos : ∀ i, 0 ≤ x i) (fin : y ∈ finishSet k (t-totalGap x))
    (rev : a*k-D ≤ reverseSum y (le_refl k)) (pa : 0 < a)
    (pb : 0 < B) (count : (r:ℝ) ≤ B*k) :
    clockSum x (sizeTerm t) ≤ B/a * exp D := by
  have eq : totalGap y = reverseSum y (le_refl k) := by
    simpa [partialTime] using reverseTime y 0 (Nat.zero_le k)
  have z : totalGap y ≤ t-totalGap x := fin.2.2
  have q : clockSum x (sizeTerm t) ≤ ∑ _i ∈ range r, exp (D-a*k) := by
    refine sum_le_sum fun i hi => exp_le_exp.mpr ?_
    have b := (nondecreasing pos (show i+1 ≤ r from mem_range.mp hi)).trans_eq (fullTime x)
    linarith
  rw [sum_const,card_range,nsmul_eq_mul,exp_sub,←mul_div_assoc] at q
  refine q.trans ?_
  rw [div_le_iff₀ (exp_pos _),div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ pa]
  have bound : (r:ℝ)*a ≤ B*exp (a*k) := by
    nlinarith only [mul_le_mul_of_nonneg_right count pa.le,
      mul_le_mul_of_nonneg_left (add_one_le_exp (a*k)) pb.le,pb]
  linarith only [mul_le_mul_of_nonneg_right bound (exp_pos D).le]

end
end TripleCount
#print axioms TripleCount.fanPrefix
#print axioms TripleCount.sizePrefix
