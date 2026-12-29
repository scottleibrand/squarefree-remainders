import Rigidity.ExchSubPower

/-! Algebra of nested deficits. The one-mark ratio bound supplies the cross
terms in the two-mark determinant after a partial update. -/
namespace Rigidity
open Real
noncomputable section

def exchMix (r x a : ℝ) := r * x + (1-r) * a

variable {r x y z w u v a b c d : ℝ}

theorem exchMix_mono (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : y ≤ x) (ha : b ≤ a) :
    exchMix r y b ≤ exchMix r x a :=
  add_le_add (mul_le_mul_of_nonneg_left hx hr)
    (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr'))

theorem exchMix_cross (hr : 0 ≤ r) (hr' : r ≤ 1) (h : u*y ≤ x*v) (g : a*v ≤ u*b)
    (ha : 0 ≤ a) (ha' : a ≤ u) (hb : 0 ≤ b) (hb' : b ≤ a) (hx : u ≤ x) :
    exchMix r u a * exchMix r y b ≤ exchMix r x a * exchMix r v b := by
  have h' : a*(y-v) ≤ b*(x-u) := by
    rcases (ha.trans ha').eq_or_lt with e|e
    · rw [show a = 0 by linarith, show b = 0 by linarith]; simp
    apply le_of_mul_le_mul_left _ e
    linear_combination a * h + (x-u) * g
  have g' : 0 ≤ 1-r := sub_nonneg.mpr hr'
  unfold exchMix
  linear_combination (r*r) * h + (r * (1-r)) * h'

theorem exchMix_det (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (ha' : a ≤ x) (hb : 0 ≤ b) (hb' : b ≤ a) (hc : 0 ≤ c) (hc' : c ≤ a) (hd : 0 ≤ d)
    (h : y*z ≤ x*w) (g : b*c ≤ a*d) (s : a*y ≤ x*b) (t : a*z ≤ x*c) :
    exchMix r y b * exchMix r z c ≤ exchMix r x a * exchMix r w d := by
  have h' : y*c + z*b ≤ x*d + w*a := by
    rcases ha.eq_or_lt with e|e
    · rw [← e, show b = 0 by linarith, show c = 0 by linarith]
      simpa using mul_nonneg hx hd
    have hx' := e.trans_le ha'
    apply le_of_mul_le_mul_left _ (mul_pos hx' e)
    have st := mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr t)
    linear_combination (a*a) * h + (x*x) * g + st
  have g' : 0 ≤ 1-r := sub_nonneg.mpr hr'
  unfold exchMix
  linear_combination (r*r) * h + ((1-r)*(1-r)) * g + (r*(1-r)) * h'

/-- Complementing the determinant reverses its sign for monotone defects. -/
theorem exchMix_complement (hx : 0 ≤ x) (hx' : x ≤ 1) (hy' : y ≤ x)
    (hz' : z ≤ x) (hw : 0 ≤ w) (h : y*z ≤ x*w) :
    (1-x)*(1-w) ≤ (1-y)*(1-z) := by
  have h' : y+z ≤ x+w := by
    rcases hx.eq_or_lt with e|e
    · linarith
    apply le_of_mul_le_mul_left _ e
    linear_combination mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr hz') + h
  have h'' : x*w-y*z ≤ x*(x+w-y-z) := by
    linear_combination mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr hz')
  nlinarith

/-- A full prefix scaled by the same factor makes every internal
increment smaller in the marked state. -/
theorem exchMix_inner (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : 0 ≤ x) (hx' : x < 1)
    (hy' : y ≤ x) (hv0 : 0 ≤ v) (hu : u ≤ x) (hv : v ≤ u) (h : u*y ≤ x*v)
    (hc : 0 ≤ c) (ha : r*x = r*u + (1-r*u)*a) (hb : r*y = r*v + (1-r*v)*c) :
    c ≤ a := by
  have h' : y-v ≤ x-u := by
    rcases hx.eq_or_lt with e|e
    · linarith
    apply le_of_mul_le_mul_left _ e
    linear_combination h + mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hy')
  have pos : 0 < 1-r*u := by nlinarith
  apply le_of_mul_le_mul_left _ pos
  nlinarith [mul_le_mul_of_nonneg_left h' hr,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hr) hc]

end
end Rigidity
