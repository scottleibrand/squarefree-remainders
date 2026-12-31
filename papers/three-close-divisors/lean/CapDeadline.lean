import CapEvent
namespace CapHistory
open MeasureTheory Real StefGeom TripleCap Set AiryClock PowerGate
noncomputable section
def initial (t : ℝ) : State := (0,fun _ => 0,t,0)
def count (n k : ℕ) := complete (fun _ => 1) n k

lemma advanceCount (W : ℕ → ℝ) (n k : ℕ) :
    complete W (n+1) k = TripleCap.next (complete W n) k := by
  induction n generalizing W with
  | zero => rfl
  | succ n ih => exact ih (TripleCap.next W)

lemma countZero (k : ℕ) : count 0 k = 1 := rfl
lemma countNone (n : ℕ) : count n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,advanceCount,TripleCap.next];exact ih

lemma countStep (n k : ℕ) : count (n+1) (k+1) = count n (k+1)+2*count n k := by
  unfold count
  rw [advanceCount,TripleCap.next]

lemma countFull {n k : ℕ} (h : n ≤ k) : count n k = 3^n := by
  induction n generalizing k with
  | zero => rw [countZero,pow_zero]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ j =>
      rw [countStep,ih (show n ≤ j+1 by omega),ih (show n ≤ j by omega),pow_succ]
      ring

lemma countPos (n k : ℕ) : 0 < count n k :=
  completePos _ (fun _ => zero_lt_one) n k

lemma constant (x : ℝ) (n k : ℕ) :
    complete (fun _ => x) n k = x*count n k := by
  induction n generalizing k with
  | zero => simp [count,complete]
  | succ n ih =>
    rw [advanceCount]
    cases k with
    | zero => rw [TripleCap.next,ih,countNone,countNone]
    | succ k => rw [TripleCap.next,ih,ih,countStep]; ring

namespace Model
variable (M : Model)
def startCost (t : ℝ) := 30*(1+63/50*(moment M.seed/(exp t)^3))

theorem deadline {v δ : ℝ} (D : Two v δ) (hw : v+2*δ ≤ 9867/10000)
    (T t : ℝ) (ht : t ≤ T) (e i : ℕ) (last : i+(e+M.horizon) = D.N) :
    M.originalEvent D.gates T D.plan e M.horizon i t (initial t) ≤
    D.plan.norm (e+M.horizon) i t * M.startCost t *
      exp ((T-log (length M.seed)-log (count M.horizon M.K))/8) := by
  have hp : 0 < v+2*δ := by linarith [D.hv,D.hd]
  have endRate : (D.gates (i+(e+M.horizon))).rate = v := by
    simp [last,Two.gates,Two.rate,not_lt.mpr (D.mark.trans D.early.le)]
  have r := M.eventBound D.gates T D.plan hp hw e M.horizon i t ht (initial t)
    rfl (Nat.zero_add _) endRate
  apply le_of_mul_le_mul_left _ (M.positiveFloor T M.horizon (initial t))
  apply r.trans
  have a : amp (initial t) = 1 := exp_zero
  have b : value M.search (initial t) = M.startCost t / 30 := by
    change amp (initial t)+amp (initial t)*(63/50*(moment M.seed/(exp t)^3)) = _
    rw [a,startCost]; ring
  have c : M.val M.horizon (initial t) = length M.seed * count M.horizon M.K :=
    constant (length M.seed) M.horizon M.K
  rw [b,floorPay,a,c,log_mul M.positive.ne' (countPos ..).ne']
  have eq : exp ((log (length M.seed)+log (count M.horizon M.K)-T)/8) *
      exp ((T-log (length M.seed)-log (count M.horizon M.K))/8) = 1 := by
    rw [← exp_add,show (log (length M.seed)+log (count M.horizon M.K)-T)/8+
      (T-log (length M.seed)-log (count M.horizon M.K))/8 = 0 by ring,exp_zero]
  exact le_of_eq (by linear_combination -(D.plan.norm (e+M.horizon) i t * M.startCost t/30) * eq)

theorem restart {v δ : ℝ} (D : Two v δ) (hw : v+2*δ ≤ 9867/10000)
    (T t : ℝ) (ht : t ≤ T) (i : ℕ) (last : i+M.horizon = D.N)
    (full : M.horizon ≤ M.K) :
    M.originalEvent D.gates T D.plan 0 M.horizon i t (initial t) ≤
      D.plan.norm M.horizon i t * M.startCost t *
        exp ((T-log (length M.seed)-M.horizon*log 3)/8) := by
  have r := M.deadline D hw T t ht 0 i (by simpa using last)
  rw [Nat.zero_add,countFull full,log_pow] at r
  exact r

theorem firstPhase {v δ : ℝ} (D : Two v δ) (hw : v+2*δ ≤ 9867/10000)
    (t m : ℝ) (ht : t ≤ log (count M.horizon M.K) - m)
    (e : ℕ) (last : e+M.horizon = D.N) :
    M.originalEvent D.gates (log (count M.horizon M.K)-m) D.plan e M.horizon 0 t (initial t) ≤
      D.plan.norm D.N 0 t * M.startCost t * exp ((-m-log (length M.seed))/8) := by
  have r := M.deadline D hw _ t ht e 0 (by omega)
  rw [last,show log (count M.horizon M.K)-m-log (length M.seed)-log (count M.horizon M.K)
    = -m-log (length M.seed) by ring] at r
  exact r
end Model
end
end CapHistory
#print axioms CapHistory.Model.firstPhase
#print axioms CapHistory.Model.restart
