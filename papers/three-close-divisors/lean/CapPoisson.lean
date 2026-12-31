import CapUnion
namespace CapHistory
open MeasureTheory Real Finset AiryClock PDF
noncomputable section

theorem orderedVolume (T t : ℝ) (n : ℕ) :
    (∫ u in t..T, (T-u)^n / (n.factorial:ℝ)) =
    (T-t)^(n+1) / ((n+1).factorial:ℝ) := by
  let f := fun u : ℝ => -((T-u)^(n+1) / ((n+1).factorial:ℝ))
  have d (u : ℝ) : HasDerivAt f ((T-u)^n / (n.factorial:ℝ)) u := by
    have z := ((((hasDerivAt_id' u).const_sub T).pow (n+1)).div_const
      (((n+1).factorial):ℝ)).neg
    unfold f
    convert z using 1
    rw [Nat.factorial_succ,Nat.cast_mul]
    simp only [Nat.add_sub_cancel]
    have pos : (0:ℝ) < ↑(n+1) := by positivity
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => d u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [f]

theorem poisson (T : ℝ) (n j : ℕ) (p : Trace) :
    paths unscored.plan n j p (terminal T) =
      if p.1 0 ≤ T then exp (p.1 0-T) * ((T-p.1 0)^n / (n.factorial:ℝ)) else 0 := by
  induction n generalizing j p with
  | zero => simp [paths,terminal]
  | succ n ih =>
    rw [← orderedVolume,← strip,paths]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s
    dsimp only
    simp only [scoreOne,one_mul,ih]
    by_cases a : p.1 0+s ≤ T <;> simp [advanceBy,nextTime,push,a]

lemma exactUnit {T : ℝ} (n : ℕ) {p : Trace} (ht : p.1 0 ≤ T)
    (A : Set Trace) (ma : MeasurableSet A) :
    exactMass T n p A ≤ exp (p.1 0-T) * ((T-p.1 0)^n / (n.factorial:ℝ)) := by
  apply (pathsMono unscored.plan n 0 p ((terminalPay T).mul (testPay ma))
    (terminalPay T) (fun q _ _ _ => mul_le_of_le_one_right ((terminalPay T).nn q)
      (testUnit A q))).trans_eq
  rw [poisson,ite_eq_left ht]

def pmf (x : ℝ) (n : ℕ) := exp (-x) * (x^n / (n.factorial:ℝ))

lemma pmfUnit {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    (∑ n ∈ range (d+1), pmf x n) ≤ 1 := by
  simp only [pmf,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hx _) (exp_pos (-x)).le).trans_eq
  rw [← exp_add,neg_add_cancel,exp_zero]

lemma poissonTilt {c : ℝ} (hc : 0 < c) (x : ℝ) (n : ℕ) :
    pmf x n = exp ((c-1)*x-n*log c) * pmf (c*x) n := by
  unfold pmf
  rw [mul_pow,← exp_log hc,← exp_nat_mul,log_exp]
  simp only [exp_log hc]
  rw [show (c-1)*x-n*log c = -x-(-(c*x)+n*log c) by ring,
    exp_sub,exp_add]
  field_simp

end
end CapHistory
#print axioms CapHistory.poisson
#print axioms CapHistory.pmfUnit
#print axioms CapHistory.poissonTilt
