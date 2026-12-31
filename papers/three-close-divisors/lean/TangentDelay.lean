import TangentPrice
import TangentFree
namespace CapHistory
open MeasureTheory Set Real Filter AiryClock Tangent PowerGate PDF
noncomputable section
variable {v δ : ℝ}

def pref (v : ℝ) (n : ℕ) (t : ℝ) := v^n * exp (v*t)

lemma prefPos (hv : 0 < v) (n : ℕ) (t : ℝ) : 0 < pref v n t := by
  unfold pref;positivity

lemma prefStep (v : ℝ) (n : ℕ) (t s : ℝ) :
    gap v s * pref v n (t+s) = pref v (n+1) t := by
  unfold gap pref
  rw [mul_mul_mul_comm,←exp_add,show -v*s+v*(t+s)=v*t by ring,pow_succ,mul_comm v]

lemma orderDelay (hv : 0 < v) (n : ℕ) (t : ℝ) {f g : ℝ → ℝ} (ng : ∀ x, 0 ≤ g x)
    (hf : ∀ a, IntegrableOn f (Ioi a))
    (r : ∀ s, g s ≤ pref v n (t+s)*f (t+s)) :
    (∫ s, g s ∂(delay hv).law) ≤ pref v (n+1) t * Tangent.integrate f t := by
  rw [delayEval,Tangent.integrate,shiftIoi f t t,sub_self,←integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg (AiryClock.nn hv x) (ng x)) ((shiftTailInt hf t 0).const_mul _) ?_
  refine Eventually.of_forall fun s => (mul_le_mul_of_nonneg_left (r s) (AiryClock.nn hv s)).trans_eq ?_
  rw [←mul_assoc,prefStep]

lemma orderHard (hv : 0 < v) (n : ℕ) (t a : ℝ) {f g : ℝ → ℝ}
    (ng : ∀ x, 0 ≤ g x) (hf : ∀ l, IntegrableOn f (Ioi l))
    (zero : ∀ s, t+s < a → g s = 0)
    (r : ∀ s, g s ≤ pref v n (t+s)*f (t+s)) :
    (∫ s, g s ∂(delay hv).law) ≤ pref v (n+1) t * Tangent.after a f t := by
  have e : Tangent.integrate ((Ici a).indicator f) t = Tangent.after a f t := by
    rw [Tangent.integrate,setIntegral_indicator measurableSet_Ici,Tangent.after,max_comm,← Ioi_inter_Ioi]
    exact setIntegral_congr_set (EventuallyEqSet.inter (EventuallyEq.refl ..) Ioi_ae_eq_Ici.symm)
  rw [← e]
  apply orderDelay hv n t ng (fun l => (hf l).indicator measurableSet_Ici)
  intro s
  by_cases u : t+s ∈ Ici a
  · rw [indicator_of_mem u]; exact r s
  rw [indicator_of_notMem u, mul_zero,zero s (lt_of_not_ge u)]

lemma cancelPref (hv : 0 < v) (n : ℕ) (t T : ℝ) :
    costChange v n t T * pref v n t = exp (t-(1-v)*T) := by
  unfold costChange pref
  rw [←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero n hv.ne'),←exp_add]
  congr 1;ring
end
end CapHistory
#print axioms CapHistory.orderHard
#print axioms CapHistory.cancelPref
