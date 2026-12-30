import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace StefOrder

/-- The joining point is included in the second maximum. -/
theorem join (early later h : ℝ) (hh : 0 ≤ h) (he : early ≤ later+h) :
    max 0 (max early later) ≤ max 0 later + h := by
  have h1 := le_max_left (0:ℝ) later
  have h2 := le_max_right (0:ℝ) later
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

/-- Deterministic exponent comparison for the soft walk weight. -/
theorem shift (m z v : ℝ) (hv : 0 ≤ v) :
    max 0 m + |z| ≤ max 0 (m-v) + |z-v| + 2*v := by
  have h : max 0 m ≤ max 0 (m-v) + v :=
    max_le (by linarith [le_max_left (0:ℝ) (m-v)])
      (by linarith [le_max_right (0:ℝ) (m-v)])
  have hz := abs_add_le (z-v) v
  rw [sub_add_cancel, abs_of_nonneg hv] at hz
  linarith

/-- Combined comparison after factoring out the positive forward test value.
p is F / f_g. d is the no-jump derivative divided by f_g.
j is the conditional post-jump value divided by f_g and common factors.
e is the indicator penalty after division by f_g. -/
theorem generator (b Q U V H p d j e : ℝ)
    (hb : 9/10 ≤ b) (hq : 1 ≤ Q) (hq' : Q ≤ 1003/1000)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hh : 0 ≤ H) (hit : U-V ≤ 2*H)
    (hp : 1 ≤ p*Q) (hp' : p ≤ Q)
    (pen : e = 0 ∨ (1 ≤ U ∧ e = p/1000))
    (deriv : d ≤ b*(p-1)+e)
    (jump : j ≤ b + 5/8*(Q-b)*U - b*H + 2/5*Q*(3*V+2/3*U)) :
    (1-b)*(1+2/5*V)*p - 3*(2/5)*V*p + (1+2/5*V)*d
      + j - (1+2/5*V)*p ≤ 0 := by
  have pl : 997/1000 ≤ p := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hp')]
  have pe : e*(1+2/5*V) ≤ 2/1000*(U+V) := by
    rcases pen with hz | ⟨h1,h2⟩
    · rw [hz]; linarith
    · rw [h2]
      nlinarith [mul_le_mul_of_nonneg_right (hp'.trans hq') hv]
  have pu : 5/8*(Q-b)+2/3*(2/5)*Q ≤ 334/1000 := by linarith
  have pv : 352/1000 ≤ 2/5*(b+3*p-3*Q) := by linarith
  have ph : 35/100*U ≤ b*H+35/100*V := by
    nlinarith [mul_le_mul_of_nonneg_right hb hh]
  have hv' : 0 ≤ 1+2/5*V := by linarith
  linarith only [mul_le_mul_of_nonneg_right deriv hv', jump, pe,
    mul_le_mul_of_nonneg_right pu hu, mul_le_mul_of_nonneg_right pv hv, ph, hu]

theorem terminal (U V a δ : ℝ) (hu : 0 < U) (hv : U^3/12 ≤ V)
    (ha : δ ≤ a) (ha' : a+2*δ ≤ 3) :
    (1:ℝ)/30 ≤ (1+2/5*V)/U^(if U ≤ 1 then a-δ else a+2*δ) := by
  rw [le_div_iff₀ (by positivity)]
  split
  next h =>
    have h1 := Real.rpow_le_one hu.le h (sub_nonneg.mpr ha)
    have h3 : 0 < U^3 := by positivity
    linarith
  next h =>
    have h3 := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) ha'
    norm_num at h3
    linarith
end StefOrder
#print axioms StefOrder.join
#print axioms StefOrder.shift
#print axioms StefOrder.generator
#print axioms StefOrder.terminal
