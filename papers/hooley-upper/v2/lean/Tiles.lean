import GridReduction
open Real MeasureTheory Set StickFour PeakUpper
noncomputable section
namespace Mesh
structure Term where
  h : ℝ
  a : ℝ
  b : ℝ

def rows (l r : NewCap.Terms) := l.flatMap fun i => r.flatMap fun j =>
  [Term.mk (i.1*j.1/2) (i.2+j.2) i.2, Term.mk (i.1*j.1/2) (i.2-j.2) i.2]
def table := rows (NewCap.axis 1) (NewCap.axis 1)
def liftA (l : NewCap.Terms) (x : ℝ) := l.map fun t => (t.1,t.2*x)
lemma lift_axis (x : ℝ) : liftA (NewCap.axis 1) x = NewCap.axis x := by
  simp [liftA,NewCap.axis]
lemma rep (u v : ℝ) :
    terms14 (u+v) u = table.map fun z => (z.h,z.a*u+z.b*v) := by
  unfold terms14 table
  rw [←lift_axis (u+v),←lift_axis u]
  generalize NewCap.axis 1 = l
  simp only [NewCap.pair,liftA,rows,List.flatMap_map,List.map_flatMap]
  apply congrArg (List.flatMap · l); funext i
  apply congrArg (List.flatMap · l); funext j
  simp [NewCap.split]
  constructor <;> ring

def rangeCost (w lo hi : ℝ) := if 0 ≤ w then w * log (1+(max (-lo) hi)^2)
  else w * log (1+(max 0 (max lo (-hi)))^2)

lemma range_le {x lo hi : ℝ} (l : lo ≤ x) (h : x ≤ hi) (w : ℝ) :
    w*log (1+x^2) ≤ rangeCost w lo hi := by
  unfold rangeCost
  split
  next hw =>
    apply mul_le_mul_of_nonneg_left _ hw
    apply log_le_log (by positivity)
    have k : |x| ≤ max (-lo) hi := abs_le.mpr
      ⟨by linarith [le_max_left (-lo) hi],h.trans (le_max_right _ _)⟩
    nlinarith [pow_le_pow_left₀ (abs_nonneg x) k 2,sq_abs x]
  next hw =>
    apply mul_le_mul_of_nonpos_left _ (le_of_not_ge hw)
    apply log_le_log (by positivity)
    have k : max 0 (max lo (-hi)) ≤ |x| := max_le (abs_nonneg x)
      (max_le (l.trans (le_abs_self _)) (by linarith [neg_le_abs x]))
    nlinarith [pow_le_pow_left₀ (le_max_left _ _) k 2,sq_abs x]

def cost (a b c d : ℝ) (z : Term) := rangeCost (-2*z.h)
  (min (z.a*a) (z.a*b)+min (z.b*c) (z.b*d))
  (max (z.a*a) (z.a*b)+max (z.b*c) (z.b*d))
lemma span {a b u : ℝ} (x : u ∈ Icc a b) (k : ℝ) :
    k*u ∈ Icc (min (k*a) (k*b)) (max (k*a) (k*b)) := by
  rcases le_total 0 k with h|h
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left x.1 h),
      le_max_of_le_right (mul_le_mul_of_nonneg_left x.2 h)⟩
  exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left x.2 h),
      le_max_of_le_left (mul_le_mul_of_nonpos_left x.1 h)⟩

theorem control {a b c d u v : ℝ} (x : u ∈ Icc a b) (y : v ∈ Icc c d) :
    -penalty (terms14 (u+v) u) 1 ≤ (table.map (cost a b c d)).sum := by
  rw [penalty,rep,List.map_map]
  generalize table = l
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.map_cons,List.sum_cons,neg_add,Function.comp_apply,div_one,←neg_mul] at *
    exact add_le_add (range_le (add_le_add (span x z.a).1 (span y z.b).1)
      (add_le_add (span x z.a).2 (span y z.b).2) _) ih
#print axioms control
end Mesh
