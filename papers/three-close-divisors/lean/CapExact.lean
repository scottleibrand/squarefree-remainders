import CapRate
namespace CapHistory
open MeasureTheory Real Set PowerGate AiryClock PDF
noncomputable section

/-- Weight of no further arrival through T at rate one. Reject arrivals
past T. At T itself the weight is 1. -/
def terminal (T : ℝ) (q : Trace) := if q.1 0 ≤ T then exp (q.1 0-T) else 0

lemma terminalPay (T : ℝ) : Pay (terminal T) := by
  apply Pay.unit
  · have m : Measurable (fun q : Trace => q.1 0) := (measurable_pi_apply 0).comp measurable_fst
    exact Measurable.ite (measurableSet_le m measurable_const)
      ((m.sub_const _).exp) measurable_const
  intro q
  unfold terminal
  split
  next h => exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (sub_nonpos.mpr h)⟩
  exact ⟨le_rfl,zero_le_one⟩

lemma terminalTail (T : ℝ) (q : Trace) (h : q.1 0 ≤ T) :
    terminal T q = ∫ s in Ioi (T-q.1 0), gap 1 s := by
  rw [tail zero_lt_one]
  simp [terminal,h]

def exactMass (T : ℝ) (n : ℕ) (p : Trace) (A : Set Trace) :=
  plain n p (fun q => terminal T q * test A q)

def costChange (v : ℝ) (n : ℕ) (t T : ℝ) := exp (-(1-v)*(T-t)) / v^n

variable {v δ : ℝ} (D : Two v δ)
def keeps (u : Hist) :=
  ∀ j, j < D.J → D.wall (j+1) ≤ u (D.N-1-j)

lemma keepsM : MeasurableSet {q : Trace | keeps D q.1} := by
  simp only [keeps,ofPred_forall]
  repeat' apply MeasurableSet.iInter; intro
  exact measurableSet_le measurable_const ((measurable_pi_apply _).comp measurable_fst)

theorem keepScores (base : D.j=0) (u : Hist) (h : keeps D u) (n i : ℕ)
    (last : i+n = D.N) (pos : 0 < n) :
    scores D.plan n i u = exp (-δ*|u 0-D.endpoint|) := by
  have hh (j : ℕ) (a : j < D.N) : D.hard j (u (D.N-1-j)) = 1 := by
    by_cases b : j < D.J
    · simp [Two.hard,b,h j b]
    simp [Two.hard,b]
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have z := hh i (by omega)
    rw [show D.N-1-i=n by omega] at z
    rw [scores]
    have e : scoreAt D.plan i (u n) =
        exp (-(if i+1 = D.N then δ else 0)*|u n-D.center i|) := by
      simp [scoreAt,Two.plan,Two.gates,D.drop,z,base]
    rw [e]
    cases n with
    | zero =>
      have a : i+1=D.N := by omega
      simp [scores,a,Two.center]
    | succ n =>
      rw [ih _ (by omega) (by omega)]
      simp [show i+1≠D.N by omega]

lemma weakTail (base : D.j=0) (hd : δ ≤ v)
    {T : ℝ} (endpt : D.endpoint=T) (t : ℝ) (q : Trace) (h : keeps D q.1) :
    terminal T q ≤ costChange v D.N t T *
      (likelihood v D.N t (q.1 0) * scores D.plan D.N 0 q.1) := by
  have pos := D.hv
  rw [keepScores D base _ h _ _ (zero_add _) (Nat.zero_lt_of_lt D.early),endpt,
    costChange,likelihood,←mul_assoc,←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ pos.ne'),
    ← exp_add,← exp_add]
  unfold terminal
  split
  next a =>
    apply exp_le_exp.mpr
    rw [abs_of_nonpos (sub_nonpos.mpr a)]
    linarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr a)]
  exact (exp_pos _).le

theorem exactCompare (base : D.j=0) (hd : δ ≤ v) (T : ℝ) (endpt : D.endpoint=T)
    (p : Trace) (A : Set Trace) (ma : MeasurableSet A) :
    exactMass T D.N p (A ∩ {q | keeps D q.1}) ≤
      costChange v D.N (p.1 0) T * paths D.plan D.N 0 p (test A) := by
  have z := D.hv
  have c : 0 ≤ costChange v D.N (p.1 0) T := by unfold costChange;positivity
  apply compareRate D.plan D.N 0 p _ c
    ((terminalPay T).mul (testPay (ma.inter (keepsM D)))) (testPay ma)
  intro q _ _ _
  by_cases a : q ∈ A ∩ {q | keeps D q.1}
  · rw [show test (A ∩ {q | keeps D q.1}) q = 1 from indicator_of_mem a _,
      show test A q = 1 from indicator_of_mem a.1 _,mul_one,mul_one]
    exact weakTail D base hd endpt _ q a.2
  have nn (n i) : 0 ≤ scores D.plan n i q.1 := by
    induction n generalizing i with
    | zero => exact zero_le_one
    | succ n ih => exact mul_nonneg ((scorePay _ _).nn _) (ih _)
  rw [show test (A ∩ {q | keeps D q.1}) q = 0 from indicator_of_notMem a _,mul_zero]
  exact mul_nonneg (mul_nonneg c (mul_nonneg (by unfold likelihood;positivity) (nn _ _)))
    ((testPay ma).nn _)

def cellEvent (T W m : ℝ) (k : ℕ) :=
  (if m=0 then {q | ends W T D.N q} else bare D T W m k) ∩ {q | keeps D q.1}

def price (T w m B : ℝ) (k : ℕ) (u : Hist) :=
  costChange v D.N (u 0) T * (if m=0 then D.plan.norm D.N 0 (u 0)
    else cellPrice D w (w+allowance D.N m) m B k u +
      D.plan.norm D.N 0 (u 0) * exp (-m/8))

/-- The actual unit-rate count contribution compared to time-only
quantities. The constant weight for exactly N arrivals appears once. -/
theorem exactCell (base : D.j=0) (rate : v+2*δ ≤ 9867/10000) (hd : δ ≤ v)
    (T W w m B : ℝ) (endpt : D.endpoint=T)
    (hw : 0 < w) (small : w < W/2) (hm : 0 ≤ m) (k : ℕ)
    (budget : T+toll*k+3*m ≤ D.N*log 3+B)
    (span : 6*(D.J-1) ≤ 11*k) (wall : exactWall D k m) (p : Trace)
    (legal : Legal p) (start : 0 ≤ p.1 0) :
    exactMass T D.N p (cellEvent D T W m k) ≤ price D T w m B k p.1 := by
  have pos := D.hv
  have c : 0 ≤ costChange v D.N (p.1 0) T := by unfold costChange; positivity
  unfold cellEvent price
  split
  · apply (exactCompare D base hd T endpt p _ (endsM W T D.N)).trans
    exact mul_le_mul_of_nonneg_left (pathUnit D.plan _ _ _ (testPay (endsM ..)) (testUnit _)) c
  apply (exactCompare D base hd T endpt p _ (bareM D T W m k)).trans
  exact mul_le_mul_of_nonneg_left
    (allRadii D base rate T W w m B hw small hm k budget span wall p legal start) c

end
end CapHistory
#print axioms CapHistory.terminalTail
#print axioms CapHistory.exactCompare
#print axioms CapHistory.exactCell
