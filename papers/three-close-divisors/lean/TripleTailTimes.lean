import TriplePrefix
import TripleParabola
namespace TripleCount
open MeasureTheory Real Finset
noncomputable section
variable {r k n : ℕ}

lemma reverseTime (x : Times n) (i : ℕ) (h : i ≤ n) :
    totalGap x = partialTime x i + reverseSum x (Nat.sub_le n i) := by
  rw [←fullTime,partialTime,partialTime,←sum_range_add_sum_Ico _ h]
  congr 1
  symm
  refine sum_bij (fun j _ => n-1-j.val) ?_ ?_ ?_ ?_
  · intro j _
    rw [mem_Ico]
    omega
  · intro a _ b _ e
    apply Fin.ext
    omega
  · intro j hj
    rw [mem_Ico] at hj
    exact ⟨⟨n-1-j,by omega⟩,mem_univ _,by simp;omega⟩
  · intro j _
    rw [gaps,dite_eq_left (by omega)]
    congr 1
    apply Fin.ext
    simp [Fin.rev];omega

lemma joinTimes (h : r+k=n) (x : Times r) (y : Times k) :
    (∀ i ≤ r, partialTime (join h x y) i = partialTime x i) ∧
    (∀ j ≤ k, partialTime (join h x y) (r+j) = totalGap x + partialTime y j) := by
  have a := samePrefix h (join h x y)
  simp only [join,MeasurableEquiv.apply_symm_apply] at a
  refine ⟨fun i hi => (a i hi).symm,?_⟩
  intro j hj
  have f : partialTime (join h x y) r = totalGap x := (a r le_rfl).symm.trans (fullTime x)
  rw [←f,partialTime,partialTime,partialTime,sum_range_add]
  congr 1
  refine sum_congr rfl ?_
  intro i hi
  have lt := lt_of_lt_of_le (mem_range.mp hi) hj
  rw [gaps,gaps,dite_eq_left (show r+i < n by omega),dite_eq_left lt]
  have z : (splitAt (beginCut h) (join h x y)).2 = y := by simp [join]
  exact congrFun z ⟨i,lt⟩

lemma nondecreasing {x : Times n} (hx : ∀ i, 0 ≤ x i) :
    Monotone (partialTime x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [partialTime,partialTime,sum_range_succ]
  exact le_add_of_nonneg_right (by unfold gaps;split; exact hx _;exact le_rfl)

def clockSum (x : Times n) (f : ℕ → ℝ → ℝ) :=
  ∑ i ∈ range n, f (i+1) (partialTime x (i+1))

theorem splitClock (h : r+k=n) (x : Times r) (y : Times k) (f : ℕ → ℝ → ℝ) :
    clockSum (join h x y) f = clockSum x f +
      ∑ i ∈ range k, f (r+(i+1)) (totalGap x + partialTime y (i+1)) := by
  obtain ⟨a,b⟩ := joinTimes h x y
  unfold clockSum
  conv_lhs => arg 1; rw [←h]
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [a _ (mem_range.mp hi)]
  · exact sum_congr rfl fun i hi => by rw [Nat.add_assoc,b _ (mem_range.mp hi)]
end
end TripleCount
#print axioms TripleCount.reverseTime
#print axioms TripleCount.splitClock
