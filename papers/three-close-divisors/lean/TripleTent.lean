import TripleAiryCells
namespace TripleCount.Tent
open Real Set
noncomputable section

/-- A perturbation in the mean coordinate. Crossing a join never
requires a lower bound on the difference between consecutive means. -/
def pulse (w c x : ℝ) := max 0 (w-|x-c|)
def moved (w a b u v x : ℝ) := x - u*pulse w a x + v*pulse w b x
variable {w a b c u v x y : ℝ}
lemma nn : 0 ≤ pulse w c x := le_max_left _ _
lemma cap (hw : 0 ≤ w) : pulse w c x ≤ w := max_le hw (sub_le_self _ (abs_nonneg _))
lemma out (h : w ≤ |x-c|) : pulse w c x = 0 := max_eq_left (sub_nonpos.mpr h)

lemma lip (w c x y : ℝ) : pulse w c x - pulse w c y ≤ |x-y| := by
  rw [sub_le_iff_le_add]
  refine max_le (add_nonneg (abs_nonneg _) nn) ?_
  have h := abs_sub_le y x c
  rw [abs_sub_comm y x] at h
  linarith only [h,show w-|y-c| ≤ pulse w c y from le_max_right _ _]

theorem diff (h : y ≤ x) (pu : 0 ≤ u) (pv : 0 ≤ v) :
    (1-u-v)*(x-y) ≤ moved w a b u v x - moved w a b u v y ∧
    moved w a b u v x - moved w a b u v y ≤ (1+u+v)*(x-y) := by
  have g (c : ℝ) : pulse w c x - pulse w c y ≤ x-y := by
    simpa [abs_of_nonneg (sub_nonneg.mpr h)] using lip w c x y
  have k (c : ℝ) : pulse w c y - pulse w c x ≤ x-y := by
    simpa [abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr h)] using lip w c y x
  unfold moved
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (g a) pu,mul_le_mul_of_nonneg_left (k b) pv]
  · linarith only [mul_le_mul_of_nonneg_left (k a) pu,mul_le_mul_of_nonneg_left (g b) pv]

theorem mono (pu : 0 ≤ u) (pv : 0 ≤ v) (sm : u+v ≤ 1) :
    Monotone (moved w a b u v) := by
  intro y x h
  exact sub_nonneg.mp (le_trans (mul_nonneg (by linarith) (sub_nonneg.mpr h)) (diff h pu pv).1)

theorem deviation (hw : 0 ≤ w) (pu : 0 ≤ u) (pv : 0 ≤ v) :
    |moved w a b u v x - x| ≤ (u+v)*w := by
  unfold moved
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (cap (c:=a) (x:=x) hw) pu,
      mul_nonneg pv (nn (w:=w) (c:=b) (x:=x)),mul_nonneg pv hw]
  · linarith only [mul_le_mul_of_nonneg_left (cap (c:=b) (x:=x) hw) pv,
      mul_nonneg pu (nn (w:=w) (c:=a) (x:=x)),mul_nonneg pu hw]
end
end TripleCount.Tent
#print axioms TripleCount.Tent.diff
#print axioms TripleCount.Tent.mono
#print axioms TripleCount.Tent.deviation
