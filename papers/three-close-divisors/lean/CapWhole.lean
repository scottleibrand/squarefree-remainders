import CapTails
namespace CapHistory
open Real Finset Classical
noncomputable section

abbrev Schedule := (n : ℕ) → Slot n → Tilt

def countPrice (T t w : ℝ) (s : Slope) (r : Schedule) (n : ℕ) :=
  if h : Middle T n then totalPrice h s (r n) w (padded t).1 else 0

def centerPrice (T t w : ℝ) (s : Slope) (r : Schedule) :=
  ∑ n ∈ range (⌊11/10*T⌋₊ + 1), countPrice T t w s r n

theorem whole (W T t w : ℝ) (d : ℕ) (s : Slope) (r : Schedule)
    (hw : 0 < w) (small : w < W/2)
    (big : 10 ≤ T) (start : 0 ≤ t) (early : t ≤ T/100) :
    partialClock W T (padded t) d ≤ centerPrice T t w s r + 2 * exp (-T/400) := by
  let p := padded t
  let f := fun n => exactMass T n p {q | ends W T n q}
  have localPrice (n) (h : Middle T n) : f n ≤ countPrice T t w s r n := by
    rw [countPrice,dite_eq_left h]
    exact middleBound h s (r n) W w hw small p (paddedLegal t) start
  have nn (n) : 0 ≤ countPrice T t w s r n := by
    by_cases h : Middle T n
    · exact (exactNN W T n p).trans (localPrice n h)
    rw [countPrice,dite_eq_right h]
  rw [partialClock,← sum_filter_add_sum_filter_not (range (d+1)) (Middle T) f]
  apply add_le_add _ (tailBound W T p d big start early)
  refine (sum_le_sum (fun n hn => localPrice n (mem_filter.mp hn).2)).trans ?_
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => nn n)
  intro n hn
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp hn).2.right))

/-- Every finite disjoint box family. Only the scheduled, unmarked
time integrals in the central count range survive on the right. -/
theorem boxesBound {t L W w : ℝ} (start : 1 ≤ t) (hl : t ≤ L)
    (big : 10 ≤ log L) (early : log t ≤ log L/100)
    (hw : 0 < w) (small : w < W/2) (s : Slope) (r : Schedule)
    {P : Finset ℕ} {a b : ℕ → ℝ} {F : PowerBoxes.Family}
    (fam : PowerBoxes.boxes W L P a b F) :
    PowerBoxes.total F (fun i => (b i-a i)/b i) ≤
      L * exp (3/2) * (centerPrice (log L) (log t) w s r + 2 * exp (-(log L)/400)) := by
  have z := start.trans hl
  exact (directBoxes start hl fam).trans (mul_le_mul_of_nonneg_left
    (whole _ _ _ _ _ s r hw small big (log_nonneg start) early) (by positivity))

end
end CapHistory
#print axioms CapHistory.whole
#print axioms CapHistory.boxesBound
