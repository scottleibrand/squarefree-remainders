import FullStatement
import SlopeModelTail

/-! For large prime rows, bound the total periodic cost directly.
A substantial extra loss requires many rows in the finite sample. -/
namespace FullScreen
open Finset Filter Real FullStatement Slope
open ShiftGap.Envelope (Good count left left_mem add_cost)
open Probe (powers)
open scoped Classical
noncomputable section
variable {B W : ℕ} {P : Finset ℕ} {a : ℝ}

lemma empty_count (n W : ℕ) : count ∅ n W = W := by
  have eq : left ∅ n W = range W := by
    ext i
    simp [left_mem]
  rw [count,eq,card_range]

lemma active_charge (tail : tailBound B ((1-a)/2))
    (pr : Good P) (big : ∀ p ∈ P, B < p) (W n : ℕ) :
    (W:ℝ) ≤ count P n W + ((W:ℝ)*((1-a)/2) + P.card) := by
  have e := add_cost (t:=∅) pr n W
  rw [empty_count,sdiff_empty] at e
  exact e.trans (add_le_add_right (add_le_add_left
    (mul_le_mul_of_nonneg_left (tail P pr big) (by positivity)) _) _)

/-- No hypothesis on the density of rows outside the chosen pool is
used in the independent model beyond the given tail budget. -/
theorem finite (tail : tailBound B ((1-a)/2)) (wp : 0 < W)
    (pr : Good P) (big : ∀ p ∈ P, B < p) :
    prob P (powers W) (a*W) ≤ exp (4*W - (((1-a)/2)*W)*log W) := by
  apply charge (fun p hp => (pr p hp).1.pos) wp (powers_size W) (low_one _ _ _)
  intro f ok lt
  unfold low at lt
  split at lt
  · rename_i few
    obtain ⟨n,le⟩ := realized pr W ok
    have sm := (Nat.cast_le.mpr le).trans_lt few
    have cost := active_charge tail (active_good pr (powers W) f)
      (fun p hp => big p (mem_filter.mp hp).1) W n
    linarith only [sm,cost]
  exact (lt_irrefl _ lt).elim

theorem decay (sm : a < 1) (tail : tailBound B ((1-a)/2)) (A : ℝ) :
    ∀ᶠ W : ℕ in atTop, ∀ P : Finset ℕ, Good P → (∀ p ∈ P, B < p) →
      prob P (powers W) (a*W) ≤ exp (-A * W) := by
  have gap : 0 < (1-a)/2 := by linarith
  filter_upwards [large_log ((4+A)/((1-a)/2)),eventually_gt_atTop 0] with W cost wp
  intro P pr big
  apply (finite tail wp pr big).trans
  rw [exp_le_exp]
  have needed := mul_le_mul_of_nonneg_left ((div_le_iff₀ gap).mp cost) (Nat.cast_nonneg (α:=ℝ) W)
  linarith only [needed]

#print axioms active_charge
#print axioms finite
#print axioms decay

end
end FullScreen
