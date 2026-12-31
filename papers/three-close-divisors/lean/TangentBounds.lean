import TangentStep
namespace Tangent
open MeasureTheory Real Set Filter
noncomputable section

/-- A one-sided exponential envelope. The constant may depend on
the chosen lower cutoff and the finite number of remaining slots. -/
structure Envelope (r : ℝ) (f : ℝ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ f x
  meas : Measurable f
  bound : ∀ a, ∃ K, 0 ≤ K ∧ ∀ x, a ≤ x → f x ≤ K*exp (r*x)

def before (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ y in Ioc a x, f y
def after (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ y in Ioi (max a x), f y

namespace Envelope
variable {r s : ℝ} {f g : ℝ → ℝ}

lemma mult (h : Envelope r f) (k : Envelope s g) :
    Envelope (r+s) (fun x => f x*g x) := by
  refine ⟨fun x => mul_nonneg (h.nn x) (k.nn x), h.meas.mul k.meas,fun a => ?_⟩
  obtain ⟨A,ha,u⟩ := h.bound a
  obtain ⟨B,hb,v⟩ := k.bound a
  refine ⟨A*B,by positivity,fun x hx => ?_⟩
  rw [add_mul,exp_add,mul_mul_mul_comm]
  exact mul_le_mul (u x hx) (v x hx) (k.nn x) (by positivity)

lemma lower (h : Envelope r f) (mg : Measurable g) (ng : ∀ x, 0 ≤ g x)
    (z : ∀ x, g x ≤ f x) : Envelope r g := by
  refine ⟨ng,mg,fun a => ?_⟩
  obtain ⟨A,ha,u⟩ := h.bound a
  exact ⟨A,ha,fun x hx => (z x).trans (u x hx)⟩

lemma add (h : Envelope r f) (k : Envelope r g) :
    Envelope r (fun x => f x+g x) := by
  refine ⟨fun x => add_nonneg (h.nn x) (k.nn x),h.meas.add k.meas,fun a => ?_⟩
  obtain ⟨A,ha,u⟩ := h.bound a
  obtain ⟨B,hb,v⟩ := k.bound a
  exact ⟨A+B,add_nonneg ha hb,fun x hx => by rw [add_mul];exact add_le_add (u x hx) (v x hx)⟩

lemma tail (h : Envelope r f) (hr : r < 0) (a : ℝ) : IntegrableOn f (Ioi a) := by
  obtain ⟨K,_,z⟩ := h.bound a
  exact ((integrableOn_exp_mul_Ioi hr a).const_mul K).mono' h.meas.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
      (Real.norm_of_nonneg (h.nn x)).trans_le (z x (le_of_lt hx)))

lemma finite (h : Envelope r f) (a b : ℝ) : IntegrableOn f (Ioc a b) := by
  obtain ⟨K,_,z⟩ := h.bound a
  have i : IntegrableOn (fun x => K*exp (r*x)) (Ioc a b) :=
    (Continuous.intervalIntegrable (by fun_prop) a b).1
  exact i.mono' h.meas.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
      (Real.norm_of_nonneg (h.nn x)).trans_le (z x hx.1.le))

lemma beforeMono (h : Envelope r f) (a : ℝ) : Monotone (before a f) :=
  fun _ _ w => massMono h.nn (h.finite ..) (Ioc_subset_Ioc le_rfl w)

lemma afterDecr (h : Envelope r f) (hr : r < 0) (a : ℝ) : Antitone (after a f) :=
  fun _ _ w => tailMono h.nn (h.tail hr) (max_le_max le_rfl w)

lemma left (h : Envelope r f) (hr : 0 < r) (a : ℝ) : Envelope r (before a f) := by
  refine ⟨fun _ => setIntegral_nonneg measurableSet_Ioc (fun x _ => h.nn x),
    (h.beforeMono _).measurable,fun _ => ?_⟩
  obtain ⟨K,hK,e⟩ := h.bound a
  refine ⟨K/r,by positivity,fun x _ => ?_⟩
  let g := fun y => K*exp (r*y)
  have ig : IntegrableOn g (Iic x) := (integrableOn_exp_mul_Iic hr x).const_mul K
  have inc : Ioc a x ⊆ Iic x := Ioc_subset_Iic_self
  apply (setIntegral_mono_on (h.finite a x) (ig.mono_set inc)
    measurableSet_Ioc (fun _ h => e _ h.1.le)).trans
  apply (massMono (f:=g) (by intro; unfold g; positivity) ig inc).trans_eq
  unfold g
  rw [integral_const_mul,integral_exp_mul_Iic hr]
  ring

lemma right (h : Envelope r f) (hr : r < 0) (a : ℝ) : Envelope r (after a f) := by
  refine ⟨fun _ => setIntegral_nonneg measurableSet_Ioi (fun x _ => h.nn x),
    (h.afterDecr hr _).measurable,fun b => ?_⟩
  obtain ⟨K,hK,e⟩ := h.bound b
  refine ⟨K/(-r),div_nonneg hK (neg_nonneg.mpr hr.le),fun x hx => ?_⟩
  apply (tailMono h.nn (h.tail hr) (le_max_right a x)).trans
  apply (setIntegral_mono_on (h.tail hr x) ((integrableOn_exp_mul_Ioi hr x).const_mul K)
    measurableSet_Ioi (fun y hy => e y (hx.trans (le_of_lt hy)))).trans_eq
  rw [integral_const_mul,integral_exp_mul_Ioi hr]
  ring
end Envelope
end
end Tangent
#print axioms Tangent.Envelope.left
#print axioms Tangent.Envelope.right
