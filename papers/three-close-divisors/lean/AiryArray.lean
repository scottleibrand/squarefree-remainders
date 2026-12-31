import AiryError
import Mathlib.Probability.ProductMeasure

/-! Arrays supplied as individual marginal laws. The product space is built
inside the proof, and array lengths may vary without changing that space. -/
noncomputable section
open Real MeasureTheory Set
namespace AiryODE
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {ρ : Measure ℝ} {μ : Measure X} {ν : Measure Y} {Z : X → ℝ} {a A M : ℝ}

theorem law_of_third (mz : Measurable Z) (ap : 0 < a) (au : a ≤ A)
    (i3 : Integrable (fun x => |Z x|^3) μ) [IsProbabilityMeasure μ]
    (center : (∫ x, Z x ∂μ) = 0) (var : (∫ x, Z x^2 ∂μ) = a)
    (third : (∫ x, |Z x|^3 ∂μ) ≤ M) : Law μ Z a A M := by
  have p (x : ℝ) : x^2 ≤ 1+|x|^3 := by
    rcases le_total |x| 1 with h|h
    · nlinarith [sq_abs x,abs_nonneg x]
    · have e := le_mul_of_one_le_right (sq_nonneg x) h
      rw [pow_succ |x| 2,sq_abs];linarith
  have i := (integrable_const (μ := μ) (1:ℝ)).add i3
  refine ⟨ap,au,i.mono' mz.aestronglyMeasurable ?_,
    i.mono' (mz.pow_const 2).aestronglyMeasurable ?_,i3,center,var,third⟩
  · filter_upwards with x
    change ‖Z x‖ ≤ 1+|Z x|^3
    rw [Real.norm_eq_abs]
    rcases le_total |Z x| 1 with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    · nlinarith [p (Z x),sq_abs (Z x)]
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact p _

theorem change_measure {e : Y → X} (he : MeasurePreserving e ν μ)
    {f : X → ℝ} (mf : Measurable f) :
    (∫ y, f (e y) ∂ν) = ∫ x, f x ∂μ := by
  rw [← integral_map_of_stronglyMeasurable he.measurable mf.stronglyMeasurable,he.map_eq]

theorem Law.pullback (p : Law μ Z a A M) (mz : Measurable Z)
    {e : Y → X} (he : MeasurePreserving e ν μ) : Law ν (Z ∘ e) a A M := by
  refine ⟨p.pos,p.upper,he.integrable_comp_of_integrable p.i,
    he.integrable_comp_of_integrable p.i2,he.integrable_comp_of_integrable p.i3,?_,?_,?_⟩
  · exact (change_measure he mz).trans p.center
  · exact (change_measure he (show Measurable (fun x => Z x^2) by fun_prop)).trans p.var
  · exact (change_measure he (show Measurable (fun x => |Z x|^3) by fun_prop)).trans_le p.third

structure Model (ρ : Measure ℝ) (X : Type*) [MeasurableSpace X] where
  grid : Grid ρ
  val : X → ℝ
  meas : Measurable val
  shift : ∀ x, MeasurePreserving (fun y => y+val x) ρ ρ

def line : Model volume ℝ := ⟨grid_volume,id,measurable_id,line_shift⟩
def integers : Model lattice ℤ := ⟨grid_lattice,fun i => i,by fun_prop,lattice_shift⟩

/-- One marginal. The lower variance requirement is imposed only on
the part of the sequence used. The charge is independent of the variance. -/
structure Entry (m : Model ρ X) (l b A M : ℝ) where
  μ : Measure X
  prob : IsProbabilityMeasure μ
  a : ℝ
  law : Law μ m.val a A M
  d : ℝ
  pos : 0 < d
  scale : dilation a d ∈ Icc l b

attribute [instance] Entry.prob

namespace Entry
variable {m : Model ρ X} {l b : ℝ}

def single (x : Entry m l b A M) : Step ρ x.μ l b A M :=
  ⟨m.val,m.meas,m.shift,x.a,x.law,dilation x.a x.d,x.scale,dilation_pos x.law.pos x.pos⟩

def joint (j : ℕ → Entry m l b A M) : Measure (ℕ → X) :=
  Measure.infinitePi (fun i => (j i).μ)

instance joint_prob (j : ℕ → Entry m l b A M) : IsProbabilityMeasure (joint j) := by
  unfold joint
  infer_instance

theorem coord (j : ℕ → Entry m l b A M) (i : ℕ) :
    MeasurePreserving (Function.eval i) (joint j) (j i).μ :=
  measurePreserving_eval_infinitePi (fun i => (j i).μ) i

def lift (j : ℕ → Entry m l b A M) (i : ℕ) : Step ρ (joint j) l b A M where
  Z := m.val ∘ Function.eval i
  meas := m.meas.comp (coord j i).measurable
  preserves x := m.shift (x i)
  a := (j i).a
  law := (j i).law.pullback m.meas (coord j i)
  r := dilation (j i).a (j i).d
  dil := (j i).scale
  pos := dilation_pos (j i).law.pos (j i).pos

theorem lift_d (j : ℕ → Entry m l b A M) (i : ℕ) : (lift j i).d = (j i).d :=
  charge_of_dilation (j i).law.pos (j i).pos

#print axioms law_of_third
#print axioms Law.pullback
#print axioms coord
#print axioms lift_d
end Entry
end AiryODE
