import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AiryHazard
open MeasureTheory Set Real Finset

/-- On the suffix of a block, shifting one gap translates every remaining
height. Its rate and all the charges telescope to the terminal rate. -/
theorem charge (rate X : ℕ → ℝ) (s h : ℝ) (n : ℕ) :
    rate 0 * (s+h) + ∑ i ∈ range n, (rate (i+1)-rate i)*(X i+h) =
      rate 0 * s + (∑ i ∈ range n, (rate (i+1)-rate i)*X i) + rate n*h := by
  simp_rw [mul_add]
  rw [sum_add_distrib,← sum_mul,sum_range_sub]
  ring

/-- A hard lower barrier makes the discounted density monotone after
factoring out the terminal exponential. -/
theorem shift (rate X : ℕ → ℝ) (s h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    let w := fun z : ℝ => if ∀ i ∈ range n, 0 ≤ X i + z then
      exp (-(rate 0 * (s+z) + ∑ i ∈ range n, (rate (i+1)-rate i)*(X i+z))) else 0
    w 0 * exp (-rate n*h) ≤ w h := by
  dsimp only
  split
  next ok =>
    have good : ∀ i ∈ range n, 0 ≤ X i + h := fun i hi => by linarith [ok i hi]
    rw [ite_eq_left good,← exp_add,charge rate X s h n]
    simp only [add_zero]
    exact le_of_eq (congrArg exp (by ring))
  next =>
    rw [zero_mul]
    split
    · exact (exp_pos _).le
    · exact le_rfl

/-- Unnormalized density version. Includes a gap already elapsed up to s. -/
theorem hazard {v s : ℝ} (hv : 0 < v) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioi s))
    (h : ∀ t > s, f s * exp (-v*(t-s)) ≤ f t) :
    f s ≤ v * ∫ t in Ioi s, f t := by
  let a := f s * exp (v*s)
  have hn : -v < 0 := by linarith
  have ht : IntegrableOn (fun t => a * exp (-v*t)) (Ioi s) :=
    (integrableOn_exp_mul_Ioi hn s).const_mul a
  have lo : (∫ t in Ioi s, a * exp (-v*t)) ≤ ∫ t in Ioi s, f t := by
    apply setIntegral_mono_on ht hf measurableSet_Ioi
    intro t ts
    dsimp [a]
    rw [mul_assoc,← exp_add,show v*s+-v*t = -v*(t-s) by ring]
    exact h t ts
  apply le_trans _ (mul_le_mul_of_nonneg_left lo hv.le)
  rw [integral_const_mul,integral_exp_mul_Ioi hn]
  unfold a
  apply le_of_eq
  rw [neg_div_neg_eq,← mul_div_assoc, mul_assoc (f s),← exp_add]
  simp [neg_mul,mul_div_cancel₀ _ hv.ne']
end AiryHazard
#print axioms AiryHazard.shift
#print axioms AiryHazard.hazard

namespace AiryHazard
open Finset

/-- X j is the height before gap j and A j the deterministic boundary increment.
All path dependence reduces to the terminal rate times total elapsed time. -/
theorem flatten (l X A gap : ℕ → ℝ) (n : ℕ)
    (recurrence : ∀ j, X (j+1) = X j + gap j - A j) :
    (∑ j ∈ range n, (l j * gap j + (l (j+1)-l j)*X (j+1))) =
      l n * X n - l 0 * X 0 + ∑ j ∈ range n, l j * A j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, recurrence n]
    ring

end AiryHazard
#print axioms AiryHazard.flatten
