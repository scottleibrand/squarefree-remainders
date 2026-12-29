import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Pressure comparison. Local estimates on free representatives, the
reserve for a missing dimension and the cost of postponing a split.
Entropy, conditional laws and the price optimizer are inputs. -/
namespace Rigidity

/-- The two remaining nonzero coefficients can coincide or be opposite.
The two pairs of outcomes cannot hit a common atom. -/
theorem twoFreeAtom (u v t q : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hlo : 1/3 ≤ q) (hhi : q ≤ 1/2) :
    (if t = 0 then q/2 else 0) + (if t = u+v then q/2 else 0) +
    (if t = u then (1-q)/2 else 0) + (if t = v then (1-q)/2 else 0)
    ≤ 2/3 := by
  by_cases a : t = 0 ∨ t = u+v
  · have noU : t ≠ u := by
      intro h
      rcases a with h₁ | h₁
      · exact hu (by linarith)
      · exact hv (by linarith)
    have noV : t ≠ v := by
      intro h
      rcases a with h₁ | h₁
      · exact hv (by linarith)
      · exact hu (by linarith)
    rw [ite_eq_right noU, ite_eq_right noV]
    split_ifs <;> linarith
  · rw [ite_eq_right (not_or.mp a).1, ite_eq_right (not_or.mp a).2]
    split_ifs <;> linarith

/-- The common-quotient atom bound saves a factor 3/2. -/
theorem commonAtomFactor {p q a : ℝ} (hp : p ≤ 2/3) (hq : q ≤ 2/3)
    (_h0 : 0 ≤ p) (h1 : 0 ≤ q) (ha : 0 ≤ a) :
    3/2 * a * Real.sqrt (p*q) ≤ a := by
  have h : Real.sqrt (p*q) ≤ 2/3 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num, by nlinarith [mul_nonneg (sub_nonneg.mpr hp) h1]⟩
  nlinarith [mul_le_mul_of_nonneg_left h ha]

/-- Constants in the comparison with the unrestricted tree. Only
Taylor bounds and the ranges on the input variables are assumed. -/
theorem priceReserve {E L D r s : ℝ}
    (lo : 8/100 ≤ E) (hi : E ≤ 39/100)
    (hr : r ≤ 1/2) (hs : 0 ≤ s) (ht : s ≤ 28/100)
    (hE : D+s*r-s^2/8 ≤ E) (hL : E-E^2/(2*(7/5)) ≤ L) :
    E ≤ (7/5)*(28/100) ∧
    D+(s+28/1000)*r ≤ (3/2)*L ∧
    D+(s+28/1000)*r ≤ (7/5)*(28/1000)+E ∧
    D+(s+28/1000)*r ≤ 2*(7/5)*(28/1000)+L := by
  have hsq : s^2 ≤ (28/100:ℝ)^2 := by nlinarith
  have hgap : D+(s+28/1000)*r ≤ E+(28/100:ℝ)^2/8+28/1000/2 := by linarith
  have hquad : 3/100 ≤ 1/2*E-3/(4*(7/5))*E^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  have hmax : E^2 ≤ (39/100:ℝ)^2 := by nlinarith
  norm_num at hL hquad
  refine ⟨by linarith, by nlinarith, by linarith, by nlinarith⟩

/-- Erasing a bottom vertex, using only the two marginal probabilities
and the lower Frechet bound for their intersection. -/
theorem erasureGain {x y z A B before after : ℝ}
    (hx : x ≤ 1/2) (hy : y ≤ 1) (hz : x+y-1 ≤ z)
    (ha : 0 ≤ A) (hab : B ≤ 2*A) (hb : 3*A ≤ 2*B)
    (old : before ≤ (x+y)*A - (2*A-B)*z)
    (new : (1+y/2)*A ≤ after) :
    A-B/2 ≤ after-before := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hab),
    mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ B-A by linarith),
    mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hb)]

/-- A positive margin survives both the cut and the endpoint charge. -/
theorem erasureMargin {A B : ℝ} (ha : 69314/100000 ≤ A)
    (hb : B ≤ 109862/100000) :
    0 < (7/5-1)*(1+(A-B/2)/(7/5)-B)-B/1000 ∧ (7/5)*(B-1) < A-B/2 := by
  constructor <;> linarith

/-- Relative to the old active price, pay for a delay on half of
the interval and raise the price on the other half. -/
theorem bottomReserve {p q : ℝ} (h : q ≤ p) (h₀ : 0 ≤ q) :
    (84/1000*q + 67/1000 * min (p-q) (q/2) +
      84/1000 * max (p-3*q/2) 0)/2 ≥ (39/1000)*p := by
  rcases le_total (p-q) (q/2) with h₁|h₁
  · rw [min_eq_left h₁, max_eq_right (show p-3*q/2 ≤ 0 by linarith)]
    linarith
  · rw [min_eq_right h₁, max_eq_left (show 0 ≤ p-3*q/2 by linarith)]
    linarith

theorem fullTreeMargin {B : ℝ} (hb : B ≤ 1099/1000) :
    0 < 39/1000*(2/7)-B/100 := by linarith

end Rigidity
