import CapPoisson
namespace CapHistory
open Real Finset
noncomputable section

lemma logCert {x q : ℝ} (hx : 0 < x) (hq : 0 < q) (n : ℕ) :
    n*(1-q⁻¹)+1-q^n/x ≤ log x := by
  have a := log_le_sub_one_of_pos (show 0 < q^n/x by positivity)
  rw [log_div (by positivity) hx.ne',log_pow] at a
  have b := log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [log_inv] at b
  linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) n)]

lemma log3Low : 1093/1000 ≤ log 3 := by
  apply le_trans _ (logCert (by norm_num) (by norm_num : (0:ℝ) < 101/100) 110)
  norm_num

lemma logHighLow : 95/1000 ≤ log (11/10) := by
  apply le_trans _ (logCert (by norm_num) (by norm_num : (0:ℝ) < 201/200) 19)
  norm_num

lemma logLowLow : -(9551/100000) ≤ log (10/11) := by
  apply le_trans _ (logCert (by norm_num) (by norm_num : (0:ℝ) < 249/250) 24)
  norm_num

lemma pmfNN {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ pmf x n := by
  unfold pmf
  positivity

theorem outerCounts {T t : ℝ} (big : 10 ≤ T) (start : 0 ≤ t) (small : t ≤ T/100)
    (n : ℕ) (h : ¬ Middle T n) :
    pmf (T-t) n ≤ exp (-T/400) *
      (pmf (10/11*(T-t)) n + pmf (11/10*(T-t)) n) := by
  have d : 0 ≤ T-t := by linarith
  by_cases low : n*log 3 ≤ T
  · rw [poissonTilt (by norm_num : (0:ℝ) < 10/11)]
    have e : (10/11-1)*(T-t)-n*log (10/11) ≤ -T/400 := by
      have nn := Nat.cast_nonneg (α:=ℝ) n
      linarith [mul_le_mul_of_nonneg_left log3Low nn,mul_le_mul_of_nonneg_left logLowLow nn]
    exact mul_le_mul (exp_le_exp.mpr e) (le_add_of_nonneg_right (pmfNN (by positivity) _))
      (pmfNN (by positivity) _) (exp_pos _).le
  have large : 5 ≤ n := by
    by_contra z
    have u : (n:ℝ) ≤ 4 := by exact_mod_cast (show n ≤ 4 by omega)
    have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    linarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) n)]
  have high : ¬(n:ℝ) ≤ 11/10*T := fun e => h ⟨large,not_le.mp low,e⟩
  rw [poissonTilt (by norm_num : (0:ℝ) < 11/10)]
  have e : (11/10-1)*(T-t)-n*log (11/10) ≤ -T/400 := by
    linarith [mul_le_mul_of_nonneg_left logHighLow (Nat.cast_nonneg (α:=ℝ) n)]
  exact mul_le_mul (exp_le_exp.mpr e) (le_add_of_nonneg_left (pmfNN (by positivity) _))
    (pmfNN (by positivity) _) (exp_pos _).le

lemma exactNN (W T : ℝ) (n : ℕ) (p : Trace) :
    0 ≤ exactMass T n p {q | ends W T n q} :=
  (pathFn unscored.plan n 0 ((terminalPay T).mul (testPay (endsM W T n)))).nn p

/- The two tails combined. The bound holds for every finite truncation
and is independent of the number of disjoint intervals. -/
open Classical in
theorem tailBound (W T : ℝ) (p : Trace) (d : ℕ)
    (big : 10 ≤ T) (start : 0 ≤ p.1 0) (small : p.1 0 ≤ T/100) :
    (∑ n ∈ (range (d+1)).filter (fun n => ¬ Middle T n),
      exactMass T n p {q | ends W T n q}) ≤ 2 * exp (-T/400) := by
  classical
  let x := T-p.1 0
  have dx : 0 ≤ x := by unfold x;linarith
  let g := fun n => exp (-T/400) * (pmf (10/11*x) n + pmf (11/10*x) n)
  have nn (n) : 0 ≤ g n := mul_nonneg (exp_pos _).le
    (add_nonneg (pmfNN (by positivity) n) (pmfNN (by positivity) n))
  refine le_trans (b:=∑ n ∈ range (d+1), g n) ?_ ?_
  · rw [sum_filter]
    refine sum_le_sum fun n _ => ?_
    split
    next h =>
      have z := exactUnit n (show p.1 0 ≤ T by linarith) _ (endsM W T n)
      rw [← neg_sub T] at z
      exact z.trans (outerCounts big start small n h)
    exact nn n
  simp only [g,← mul_sum,sum_add_distrib]
  rw [mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith [pmfUnit (show 0 ≤ 10/11*x by positivity) d,
    pmfUnit (show 0 ≤ 11/10*x by positivity) d]

end
end CapHistory
#print axioms CapHistory.outerCounts
#print axioms CapHistory.tailBound
