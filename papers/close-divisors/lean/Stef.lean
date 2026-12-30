import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Stef

/-- Integrated translate loss (including the double shift). -/
theorem overlap (j k W t loss : ℝ) (hw : 0 < W) (ht : 0 < t)
    (hj : 2*t*j ≤ W^2) (hk : 4*t*k ≤ W^2)
    (hl : loss * W ≤ 2*j+k) :
    loss ≤ 5/4*(W/t) := by
  rw [← mul_div_assoc, le_div_iff₀ ht]
  apply le_of_mul_le_mul_right _ hw
  nlinarith [mul_le_mul_of_nonneg_right hl ht.le]

theorem coeff (b : ℝ) (hb : 9/10 ≤ b) :
    5/8*(1-b)+2/3*(2/5) ≤ b*(2/5) := by linarith

/-- Average killed chord and second moment estimates imply discounted drift. -/
theorem drift (b U V H loss Q N : ℝ) (hb : 9/10 ≤ b) (hb' : b ≤ 1)
    (hu : 0 ≤ U) (hh : 0 ≤ H) (hit : U-V ≤ 2*H)
    (hover : loss ≤ 5/4*U)
    (chord : Q ≤ b+(1-b)*loss/2-b*H)
    (second : N ≤ 3*V+2/3*U) :
    -3*(2/5)*V + (Q+2/5*N-(1+2/5*V)) + (1-b)*(1+2/5*V) ≤ 0 := by
  have cost : 2/5*U ≤ H+2/5*V := by linarith
  have bn : 0 ≤ b := by linarith
  nlinarith [mul_le_mul_of_nonneg_left cost bn,
    mul_le_mul_of_nonneg_right (coeff b hb) hu,
    mul_le_mul_of_nonneg_left hover (sub_nonneg.mpr hb')]

/-- Rearrangement with inner and outer differences from the centered interval. -/
theorem moment (M W inside outside missed extra : ℝ)
    (mass : missed = extra) (split : M = inside + outside)
    (inner : W^3/12 - inside ≤ (W/2)^2*missed)
    (outer : (W/2)^2*extra ≤ outside) : W^3/12 ≤ M := by
  rw [mass] at inner
  linarith

/-- Coercivity of the dimensionless potential. -/
theorem terminal (U V a : ℝ) (hu : 0 < U) (hv : U^3/12 ≤ V)
    (ha : 0 ≤ a) (ha' : a ≤ 3) : (1:ℝ)/30 ≤ (1+2/5*V)/U^a := by
  rw [le_div_iff₀ (by positivity : 0 < U^a)]
  rcases le_total U 1 with h|h
  · have h1 := Real.rpow_le_one hu.le h ha
    have h3 : 0 < U^3 := by positivity
    linarith
  · have h3 := Real.rpow_le_rpow_of_exponent_le h ha'
    norm_num at h3
    linarith

theorem exponent (a b T t : ℝ) :
    a*T + (1-b)*(t-T) = (1-b)*t - (1-b-a)*T := by ring
end Stef
#print axioms Stef.overlap
#print axioms Stef.coeff
#print axioms Stef.drift
#print axioms Stef.moment
#print axioms Stef.terminal
#print axioms Stef.exponent
