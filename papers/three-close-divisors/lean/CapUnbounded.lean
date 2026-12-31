import CapRadius
namespace CapHistory
open MeasureTheory Set Real Finset PowerGate AiryClock
noncomputable section
variable {v δ : ℝ} (D : Two v δ)

def bare (T W m : ℝ) (k : ℕ) : Set Trace :=
  {q | ends W T D.N q ∧ reaches D m k q.1}

lemma bareM (T W m : ℝ) (k : ℕ) : MeasurableSet (bare D T W m k) :=
  (endsM ..).inter (reachesM ..)

lemma overload {p q : Trace} (start : 0 ≤ p.1 0)
    (old : back D.N q = p) (law : Legal q) (w L : ℝ) (hw : 0 < w)
    (large : ¬radii D w (w+L) q) :
    ∃ a r, 0 ≤ a ∧ a+r = 0+D.N ∧ L ≤ sizeAt a (back r q) := by
  unfold radii at large
  push Not at large
  obtain ⟨j,h⟩ := large
  have cut := D.early
  have left := j.isLt
  let r := D.N-(j.val+1)
  let z := back r q
  have pos : 0 ≤ z.1 0 := by
    rw [←old] at start
    have a : q.1 D.N ≤ q.1 r := law.1 (Nat.sub_le ..)
    simpa [z,back,dropH] using (show 0 ≤ q.1 r from
      (show 0 ≤ q.1 D.N by simpa [back,dropH] using start).trans a)
  refine ⟨j.val+1,r,Nat.zero_le _,by unfold r;omega,?_⟩
  change ¬ spread j.val z + w ≤ (w+L)*exp (z.1 0) at h
  rw [not_le] at h
  change L ≤ sizeAt _ z
  rw [sizeAt,le_div_iff₀ (exp_pos _),sum_range_succ']
  unfold spread at h
  linarith [le_mul_of_one_le_right hw.le (one_le_exp_iff.mpr pos),abs_nonneg (z.2 0)]

def tailCost (l L : ℝ) (N : ℕ) := (1+N*debit l) / exp (l*L)

theorem badRadius (rate : v+2*δ ≤ 1) (l L : ℝ) (hl : 1 ≤ l)
    (w : ℝ) (hw : 0 < w) (p : Trace) (legal : Legal p) (start : 0 ≤ p.1 0)
    {f : Trace → ℝ} (hf : Pay f) (unit : ∀ q, f q ≤ 1)
    (large : ∀ q, 0 < f q → ¬radii D w (w+L) q) :
    paths D.plan D.N 0 p f ≤ D.plan.norm D.N 0 (p.1 0) * tailCost l L D.N := by
  have last : (D.gates (0+D.N)).rate = v := by
    simpa only [Nat.zero_add] using endRate D (i:=0) (n:=D.N) (zero_add _)
  have z := maxLoad D.plan rate D.N 0 last l L hl p hf unit
    (fun q h law u => overload D start h (law legal) w L hw (large q u))
  rw [tailCost,←mul_div_assoc,le_div_iff₀ (exp_pos _),mul_comm]
  simpa [sizeAt] using z

theorem fullRadius (base : D.j=0) (rate : v+2*δ ≤ 9867/10000) (T W w l L m B : ℝ)
    (hw : 0 < w) (small : w < W/2) (hl : 1 ≤ l) (hL : 0 ≤ L) (k : ℕ)
    (budget : T+toll*k+3*m ≤ D.N*log 3+B)
    (span : 6*(D.J-1) ≤ 11*k) (wall : exactWall D k m) (p : Trace)
    (legal : Legal p) (start : 0 ≤ p.1 0) :
    paths D.plan D.N 0 p (test (bare D T W m k)) ≤
      cellPrice D w (w+L) m B k p.1 + D.plan.norm D.N 0 (p.1 0) * tailCost l L D.N := by
  let C := cellSet D T W w (w+L) m k
  let A := bare D T W m k
  have mc : MeasurableSet C := cellM ..
  have ma : MeasurableSet A := bareM ..
  have b := testPay (ma.diff mc)
  apply (pathsMono D.plan D.N 0 p (testPay ma) ((testPay mc).add b) ?_).trans
  · rw [pathsAdd D.plan _ _ _ (testPay mc) b]
    apply add_le_add (cellBound D base rate T W w _ m B hw small (by positivity) k budget span wall p)
    apply badRadius D (by linarith) l L hl w hw p legal start b (testUnit _)
    intro q z rad
    obtain ⟨⟨h,a⟩,no⟩ := testPos.mp z
    exact no ⟨h,a,rad⟩
  intro q _ _ _
  by_cases h : q ∈ C
  · rw [show test C q = 1 from indicator_of_mem h _]
    exact (testUnit A q).trans (le_add_of_nonneg_right (b.nn q))
  by_cases a : q ∈ A <;> simp [test,h,a]

/-- Choose the threshold so that overload costs one unmarked
normalizer at the very same discount as the stopped search. -/
def allowance (N : ℕ) (m : ℝ) := log (1+N*debit 1) + m/8

lemma allowanceNN (N : ℕ) {m : ℝ} (hm : 0 ≤ m) : 0 ≤ allowance N m :=
  add_nonneg (log_nonneg (le_add_of_nonneg_right (by unfold debit;positivity))) (by positivity)

theorem balance (N : ℕ) (m : ℝ) : tailCost 1 (allowance N m) N = exp (-m/8) := by
  have h : 0 < 1+N*debit 1 := by unfold debit;positivity
  rw [tailCost,allowance,one_mul,exp_add,exp_log h,neg_div,exp_neg]
  field_simp

theorem allRadii (base : D.j=0) (rate : v+2*δ ≤ 9867/10000) (T W w m B : ℝ)
    (hw : 0 < w) (small : w < W/2) (hm : 0 ≤ m) (k : ℕ)
    (budget : T+toll*k+3*m ≤ D.N*log 3+B)
    (span : 6*(D.J-1) ≤ 11*k) (wall : exactWall D k m) (p : Trace)
    (legal : Legal p) (start : 0 ≤ p.1 0) :
    paths D.plan D.N 0 p (test (bare D T W m k)) ≤
      cellPrice D w (w+allowance D.N m) m B k p.1 +
      D.plan.norm D.N 0 (p.1 0) * exp (-m/8) := by
  simpa only [balance] using fullRadius D base rate T W w 1 (allowance D.N m) m B hw small
    le_rfl (allowanceNN _ hm) k budget span wall p legal start

end
end CapHistory
#print axioms CapHistory.badRadius
#print axioms CapHistory.allRadii
