import Sweep

/-! A common segment totals to the difference of two soft maxima.
Two successive updates from opposite branches give identical values
in either order, with a specified separation in their derivatives. -/
namespace Ties
noncomputable section

def swing (t u : ℝ) (x c : Cell) := pushSoft t u (x+c) - pushSoft t u x

def mode (t u v : ℝ) (x y c : Cell) := swing t v y (swing t u x c)

variable {t : ℝ} {x y c : Cell}

lemma swing_value (u : ℝ) (x c : Cell) :
    (swing t u x c).1 = t * (lg (x.1/t + c.1/t)-lg (x.1/t)) := by
  simp only [swing,Prod.fst_sub,Prod.fst_add,pushSoft,soft,lg,add_div]
  ring

lemma combine (ht : 0 < t) (u : ℝ) (x y c : Cell) :
    (y.1+(swing t u x c).1)/t = after (y.1/t) (x.1/t) (c.1/t) := by
  rw [swing_value,add_div,mul_div_cancel_left₀ _ ht.ne']
  rfl

lemma mode_value (ht : 0 < t) (u v : ℝ) (x y c : Cell) :
    (mode t u v x y c).1 =
      t * (lg (after (y.1/t) (x.1/t) (c.1/t)) - lg (y.1/t)) := by
  rw [mode,swing_value,←add_div,combine ht]

theorem mode_same (ht : 0 < t) (u v : ℝ) (x y c : Cell) :
    (mode t v u y x c).1 = (mode t u v x y c).1 := by
  rw [mode_value ht,mode_value ht]
  have h := tie_value (x.1/t) (y.1/t) (c.1/t)
  unfold first second at h
  simp only [soft_one] at h
  unfold after at h ⊢
  linear_combination -t*h

lemma swing_dot (t u : ℝ) (x c : Cell) :
    (swing t u x c).2 =
      response u (x.2+c.2) ((x.1+c.1)/t) - response u x.2 (x.1/t) := rfl

theorem mode_signal (ht : 0 < t) (hx : x.2 = 0) (hy : y.2 = 0) (hc : c.2 = 0) :
    ((mode t 0 t y x c).2 - (mode t t 0 x y c).2) / t =
    jump (x.1/t) (y.1/t) (c.1/t) := by
  rw [mode,mode,swing_dot,swing_dot t 0 y (swing t t x c),
    combine ht,combine ht,swing_dot,swing_dot,hx,hy,hc]
  unfold response jump
  rw [div_eq_iff ht.ne', add_div x.1]
  ring

#print axioms mode_same
#print axioms mode_signal
end
end Ties
