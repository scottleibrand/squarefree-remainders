import StefOrder
import StefChord
import StefKernel
import Stef
namespace StefOrder
open Real MeasureTheory Filter

noncomputable def b0 : ℝ := 1/log 3
noncomputable def a0 : ℝ := log (log 3)/log 3
noncomputable def Q0 : ℝ := exp (2/1000*log 3)

/-- The ratio of the expected soft walk weights only needs an upper bound.
Killing is encoded by h=1. -/
theorem jumpPoint {r w h : ℝ} (lo : 1 ≤ r) (hi : r ≤ 3)
    (hw : w ≤ exp (2/1000*(log 3-log r)))
    (kill : h=0 ∨ h=1) :
    (1-h)*exp (-a0*log r)*w ≤ b0 + ((Q0-b0)/2)*(3-r) - b0*h := by
  obtain ⟨_,hb,ha,_,_,hend,_⟩ := parameters _ rfl
  have hQ : 1 ≤ Q0 := Real.one_le_exp_iff.mpr (by linarith [log_three_gt_d9])
  have h0 : b0 ≤ Q0 := hb.trans hQ
  rcases kill with h | h
  · rw [h,sub_zero,one_mul,mul_zero,sub_zero]
    apply (mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans
    rw [← exp_add]
    have pos : 0 ≤ a0 + 2/1000 := by unfold a0; linarith
    have hc := chord (q:=2/1000*log 3) lo hi pos
    unfold a0 at *
    rw [hend] at hc
    rw [show -(log (log 3)/log 3)*log r + 2/1000*(log 3-log r) =
        2/1000*log 3 - (log (log 3)/log 3+2/1000)*log r by ring]
    unfold b0 Q0
    linarith
  · rw [h, sub_self,zero_mul,zero_mul,mul_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hi)]

variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]

/-- Full jump cost, normalized by the forward weight. The law need not
make length, survival and moment independent. -/
theorem jumpAverage (r w h m : S → ℝ) (U V : ℝ)
    (lo : ∀ x, 1 ≤ r x) (hi : ∀ x, r x ≤ 3)
    (kill : ∀ x, h x=0 ∨ h x=1)
    (hw : ∀ x, w x ≤ exp (2/1000*(log 3-log (r x))))
    (wn : ∀ x, 0 ≤ w x) (mn : ∀ x, 0 ≤ m x)
    (il : Integrable (fun x => 3-r x) μ) (ih : Integrable h μ)
    (im : Integrable m μ)
    (iv : Integrable (fun x => (1-h x)*exp (-a0*log (r x))*w x) μ)
    (loss : (∫ x, 3-r x ∂μ) ≤ 5/4*U)
    (mom : (∫ x, m x ∂μ) ≤ 3*V+2/3*U) :
    (∫ x, (1-h x)*exp (-a0*log (r x))*w x*(1+2/5*m x) ∂μ) ≤
    b0 + 5/8*(Q0-b0)*U - b0*(∫ x, h x ∂μ) + 2/5*Q0*(3*V+2/3*U) := by
  let v := fun x => (1-h x)*exp (-a0*log (r x))*w x
  have nn (x) : 0 ≤ v x := by
    have h1 : 0 ≤ 1-h x := by rcases kill x with e|e <;> linarith
    exact mul_nonneg (mul_nonneg h1 (exp_pos _).le) (wn x)
  have hQ : 0 ≤ Q0 := (exp_pos _).le
  have hb : b0 ≤ Q0 := (parameters _ rfl).2.1.trans
    (Real.one_le_exp_iff.mpr (by linarith [log_three_gt_d9]))
  have pt (x) := jumpPoint (lo x) (hi x) (hw x) (kill x)
  have av := chordAverage μ v _ h b0 Q0 U hb nn il ih loss pt
  have upper (x) : v x ≤ Q0 := by
    have e : 0 ≤ b0*h x := mul_nonneg (by unfold b0; positivity)
      (by rcases kill x with e|e <;> linarith)
    unfold v
    nlinarith [pt x, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (lo x))]
  have maj (x) : v x * (1+2/5*m x) ≤ v x + 2/5*Q0*m x := by
    nlinarith [mul_le_mul_of_nonneg_right (upper x) (mn x)]
  have ht : Integrable v μ := iv
  have bound := integral_mono_of_nonneg
    (Eventually.of_forall (fun x => mul_nonneg (nn x) (show 0 ≤ 1+2/5*m x by linarith [mn x])))
    (ht.add (im.const_mul (2/5*Q0))) (Eventually.of_forall maj)
  simp only [Pi.add_apply] at bound
  rw [integral_add ht (im.const_mul (2/5*Q0)),integral_const_mul] at bound
  exact bound.trans (add_le_add av (mul_le_mul_of_nonneg_left mom (by positivity)))
end StefOrder

namespace StefOrder
open Real MeasureTheory Filter
variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]

/-- From a jump model to the full normalized drift. Values w and p are
ratios to the test at the forward point y+log 3. d is the normalized
upper derivative of the test along no arrivals. -/
theorem checkedDrift (r w h m : S → ℝ) (U V p d : ℝ)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (lo : ∀ x, 1 ≤ r x) (hi : ∀ x, r x ≤ 3)
    (kill : ∀ x, h x=0 ∨ h x=1)
    (hw : ∀ x, w x ≤ exp (2/1000*(log 3-log (r x))))
    (wn : ∀ x, 0 ≤ w x) (mn : ∀ x, 0 ≤ m x)
    (il : Integrable (fun x => 3-r x) μ) (ih : Integrable h μ)
    (im : Integrable m μ)
    (iv : Integrable (fun x => (1-h x)*exp (-a0*log (r x))*w x) μ)
    (loss : (∫ x, 3-r x ∂μ) ≤ 5/4*U)
    (mom : (∫ x, m x ∂μ) ≤ 3*V+2/3*U)
    (hit : U-V ≤ 2*(∫ x, h x ∂μ))
    (p1 : 1 ≤ p*Q0) (p2 : p ≤ Q0)
    (deriv : d ≤ b0*(p-1) + if 1 ≤ U then p/1000 else 0) :
    (1-b0)*(1+2/5*V)*p - 3*(2/5)*V*p + (1+2/5*V)*d +
    (∫ x, (1-h x)*exp (-a0*log (r x))*w x*(1+2/5*m x) ∂μ) -
    (1+2/5*V)*p ≤ 0 := by
  have pq := parameters _ rfl
  have hitnn : 0 ≤ ∫ x, h x ∂μ := integral_nonneg (fun x => by
    change (0:ℝ) ≤ h x
    rcases kill x with e|e <;> linarith)
  exact generator _ _ _ _ _ _ _ _ _ pq.1
    (Real.one_le_exp_iff.mpr (by linarith [log_three_gt_d9]))
    pq.2.2.2.2.1 hu hv hitnn hit p1 p2
    (by split <;> tauto)
    deriv (jumpAverage μ r w h m U V lo hi kill hw wn mn il ih im iv loss mom)

end StefOrder
#print axioms StefOrder.jumpPoint
#print axioms StefOrder.jumpAverage
#print axioms StefOrder.checkedDrift
