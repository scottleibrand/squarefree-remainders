import CapChoose
namespace CapHistory
open Classical Real MeasureTheory Set PowerGate AiryClock
noncomputable section

/-- The sum may use a different change of measure for every slot. -/
structure Tilt where
  v : ℝ
  δ : ℝ
  hv : 0 < v
  hd : 0 ≤ δ
  weak : δ ≤ v
  rate : v+2*δ ≤ 9867/10000

structure Middle (T : ℝ) (N : ℕ) : Prop where
  large : 5 ≤ N
  left : T < N * log 3
  right : (N:ℝ) ≤ 11 / 10 * T

structure Slope where
  s : ℝ
  lo : 0 ≤ s
  hi : s ≤ 8/5

abbrev Slot (N : ℕ) := Fin ((N+1)/2+1) × Fin (⌊N*log 3⌋₊+1)

open Classical in
def slots (T : ℝ) (N : ℕ) := Finset.univ.filter
  (fun a : Slot N => balanced N T a.1.val a.2.val)

variable {T : ℝ} {N : ℕ} (h : Middle T N) (s : Slope) (r : Slot N → Tilt)

def rule (h : Middle T N) (s : Slope) (r : Slot N → Tilt)
    (a : Slot N) : Two (r a).v (r a).δ where
  hv := (r a).hv
  hd := (r a).hd
  N := N
  J := horizon s.s a.1
  j := 0
  early := horizonEarly s.lo s.hi h.large (Nat.le_of_lt_succ a.1.isLt)
  mark := Nat.zero_le _
  wall := fun i => log (count i a.1) - a.2.val - 1
  endpoint := T

def part (h : Middle T N) (s : Slope) (r : Slot N → Tilt) (W : ℝ) (a : Slot N) :=
  cellEvent (rule h s r a) T W a.2.val a.1.val

lemma partM (W : ℝ) (a : Slot N) : MeasurableSet (part h s r W a) := by
  unfold part cellEvent
  split
  · exact (endsM ..).inter (keepsM _)
  exact (bareM ..).inter (keepsM _)

theorem covers (W : ℝ) (q : Trace) (legal : Legal q) (start : 0 ≤ q.1 N)
    (z : ends W T N q) : ∃ a ∈ slots T N, q ∈ part h s r W a := by
  obtain ⟨k,m,k1,m1,b,a,c⟩ := chooseCell s.lo s.hi h.large h.left h.right
    (fun _ hj => start.trans (legal.1 hj)) legal.1
  let i : Slot N := (⟨k,Nat.lt_succ_of_le k1⟩,⟨m,Nat.lt_succ_of_le m1⟩)
  refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩,?_,a⟩
  split
  · exact z
  next ne =>
    obtain ⟨j,hj,hq⟩ := c.resolve_left (fun hm => ne (by change (m:ℝ)=0; simp [hm]))
    refine ⟨z,⟨j,hj⟩,?_⟩
    change q.1 (N-(j+1)) ∈ Icc (deadline k (j+1) m-1) (deadline k (j+1) m)
    rw [show N-(j+1)=N-1-j by omega]
    exact ⟨a j hj,hq⟩

def totalPrice (h : Middle T N) (s : Slope) (r : Slot N → Tilt) (w : ℝ) (u : Hist) :=
  ∑ a ∈ slots T N, price (rule h s r a) T w a.2.val slack a.1.val u

/-- All paths at exactly N arrivals in the middle count range. The
right hand side only depends on the initial time history. -/
theorem middleBound (W w : ℝ) (hw : 0 < w) (small : w < W/2) (p : Trace)
    (legal : Legal p) (start : 0 ≤ p.1 0) :
    exactMass T N p {q | ends W T N q} ≤ totalPrice h s r w p.1 := by
  let f := fun a q => terminal T q * test (part h s r W a) q
  have pay (a) : Pay (f a) := (terminalPay T).mul (testPay (partM h s r W a))
  apply (pathsMono unscored.plan N 0 p ((terminalPay T).mul (testPay (endsM W T N)))
    (Pay.sum (slots T N) (fun a _ => pay a)) ?_).trans
  · rw [pathsSum _ _ _ _ _ (fun a _ => pay a)]
    refine Finset.sum_le_sum fun a ha => ?_
    have ba : balanced N T a.1 a.2 := (Finset.mem_filter.mp ha).2
    have b : T + toll * a.1.val + 3 * a.2.val ≤ N * log 3 + slack := by linarith [ba.2]
    exact exactCell (rule h s r a) rfl (r a).rate (r a).weak T W w _ slack rfl hw small
      (Nat.cast_nonneg _) a.1.val b (horizonSpan s.lo s.hi _).1 (fun _ _ => rfl) p legal start
  intro q hq _ lq
  have nn (a) (_ : a ∈ slots T N) := (pay a).nn q
  by_cases e : ends W T N q
  · have q0 : 0 ≤ q.1 N := by simpa [← hq,back,dropH] using start
    obtain ⟨a,ha,za⟩ := covers h s r W q (lq legal) q0 e
    apply le_trans _ (Finset.single_le_sum (f:=fun a => f a q) nn ha)
    unfold f
    rw [show test (part h s r W a) q = 1 from indicator_of_mem za _]
    exact mul_le_mul_of_nonneg_left (testUnit _ _) ((terminalPay T).nn q)
  rw [show test {q | ends W T N q} q = 0 from indicator_of_notMem (show q ∉ {q | ends W T N q} from e) _,mul_zero]
  exact Finset.sum_nonneg nn

end
end CapHistory
#print axioms CapHistory.covers
#print axioms CapHistory.middleBound
