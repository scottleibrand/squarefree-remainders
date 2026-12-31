import AirySmooth

/-! The two-sided smoothing argument uses only the variance at the reserved
ends. There is no exponential-moment or fourth-moment term. -/
noncomputable section
open Set Real MeasureTheory
namespace AiryODE.Smoothing
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p q c d a A M t h k C : ℝ} {Z F : Ω → ℝ} {f : ℝ → ℝ}

structure Centered (μ : Measure Ω) (Z : Ω → ℝ) (A : ℝ) : Prop where
  i : Integrable Z μ
  i2 : Integrable (fun x => Z x^2) μ
  mean : (∫ x, Z x ∂μ) = 0
  bound : (∫ x, Z x^2 ∂μ) ≤ A

omit [IsProbabilityMeasure μ] in
theorem center (law : Law μ Z a A M) : Centered μ Z A :=
  ⟨law.i,law.i2,law.center,law.var.trans_le law.upper⟩

theorem expect (law : Centered μ Z A) (hc : c^2 ≤ 1) (hp : p^2 ≤ 1)
    (hC : 0 ≤ C) (mf : Measurable F) (nn : ∀ x, 0 ≤ F x)
    (ub : ∀ x, F x ≤ C * ramp c p (t+k*Z x)) :
    Integrable F μ ∧
    (∫ x, F x ∂μ) ≤ C * exp (3*A*k^2) * ramp c p t := by
  let R := ramp c p t
  let L := slope c p t * k
  let D := 3*R*k^2
  have rp : 0 < R := ramp_pos _ _ _
  have dp : 0 ≤ D := by unfold D;positivity
  have j : Integrable (fun x => R+L*Z x) μ :=
    (integrable_const R).add (law.i.const_mul L)
  have l : Integrable (fun x => C*(R+L*Z x+D*Z x^2)) μ :=
    (j.add (law.i2.const_mul D)).const_mul C
  have e (x : Ω) : F x ≤ C*(R+L*Z x+D*Z x^2) := by
    refine (ub x).trans (mul_le_mul_of_nonneg_left ((quadratic hc hp t (k*Z x)).trans
      (le_of_eq ?_)) hC)
    unfold R L D
    ring
  have i : Integrable F μ := by
    apply l.mono' mf.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (nn x)]
    exact e x
  refine ⟨i,(integral_mono i l e).trans ?_⟩
  rw [integral_const_mul,integral_add j (law.i2.const_mul D),
    integral_add (integrable_const R) (law.i.const_mul L),integral_const_mul,
    integral_const_mul,law.mean,integral_const,probReal_univ,one_smul,mul_zero,add_zero]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left law.bound dp)) hC) ?_
  rw [show R+D*A=(3*A*k^2+1)*R by unfold D;ring,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_one_le_exp _) hC) rp.le

theorem damp (hh : 0 < h) (hq : p ≤ q) (hd : 2*(q-p) ≤ d*h^2)
    (c : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    exp (-(d*h^3)*y) * ramp c p (h*y) ≤ ramp c q (h*y) := by
  rw [show -(d*h^3)*y = -(d*h^2*(h*y)) by ring]
  exact suppress _ (mul_nonneg hh.le hy) hq hd

theorem push (law : Centered μ Z A) (mz : Measurable Z) (hc : c^2 ≤ 1)
    (hh : 0 < h) (hq : p ≤ q) (hq1 : q^2 ≤ 1) (hd : 2*(q-p) ≤ d*h^2)
    (hC : 0 ≤ C) (mf : Measurable f) (nn : ∀ y, 0 ≤ f y)
    (ub : ∀ y, 0 ≤ y → f y ≤ C * ramp c p (h*y)) (x : ℝ) :
    Integrable (fun z => arrival (d*h^3) f (x+Z z)) μ ∧
    (∫ z, arrival (d*h^3) f (x+Z z) ∂μ) ≤ C * exp (3*A*h^2) * ramp c q (h*x) := by
  refine expect (k := h) law hc hq1 hC ((arrival_meas _ mf).comp
    (show Measurable (fun z => x + Z z) from measurable_const.add mz)) ?_ ?_
  · intro z
    rw [arrival]
    apply mul_nonneg (exp_pos _).le
    by_cases a : 0 ≤ x+Z z
    · rw [cut_right a];exact nn _
    · rw [cut_left (lt_of_not_ge a)]
  intro z
  rw [arrival,← mul_add]
  by_cases a : 0 ≤ x+Z z
  · rw [cut_right a]
    refine (mul_le_mul_of_nonneg_left (ub _ a) (exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (damp hh hq hd c a) hC
  · rw [cut_left (lt_of_not_ge a),mul_zero]
    exact mul_nonneg hC (ramp_pos _ _ _).le

#print axioms expect
#print axioms push
end AiryODE.Smoothing

namespace AiryODE.Smoothing
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p q c d a A h C : ℝ} {Z : Ω → ℝ} {f : ℝ → ℝ}

def pull (μ : Measure Ω) (Z : Ω → ℝ) (d : ℝ) (f : ℝ → ℝ) :=
  cut (fun y => exp (-d*y) * ∫ z, cut f (y-Z z) ∂μ)

structure Bound (h c p C : ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ y, 0 ≤ f y
  Cnn : 0 ≤ C
  le : ∀ y, 0 ≤ y → f y ≤ C * ramp c p (h*y)

theorem cut_nn (nn : ∀ x, 0 ≤ f x) (x : ℝ) : 0 ≤ cut f x :=
  indicator_nonneg (fun y _ => nn y) _

theorem arrival_nn (d : ℝ) (nn : ∀ x, 0 ≤ f x) (x : ℝ) :
    0 ≤ arrival d f x := mul_nonneg (exp_pos _).le (cut_nn nn x)

theorem Bound.forward (b : Bound h c p C f) (law : Centered μ Z A) (mz : Measurable Z)
    (hc : c^2 ≤ 1) (hh : 0 < h) (hq : p ≤ q) (hq1 : q^2 ≤ 1)
    (hd : 2*(q-p) ≤ d*h^2) :
    Bound h c q (C*exp (3*A*h^2)) (kernel μ Z (d*h^3) f) := by
  refine ⟨kernel_meas mz _ b.meas, fun x => cut_nn (fun a =>
    integral_nonneg (fun _ => arrival_nn _ b.nn _)) x,mul_nonneg b.Cnn (exp_pos _).le,?_⟩
  intro x hx
  rw [kernel,cut_right hx]
  exact (push law mz hc hh hq hq1 hd b.Cnn b.meas b.nn b.le x).2

theorem Bound.reverse (b : Bound h c p C f) (law : Centered μ Z A) (mz : Measurable Z)
    (hc : c^2 ≤ 1) (hh : 0 < h) (hq : p ≤ q) (hp : p^2 ≤ 1)
    (hd : 2*(q-p) ≤ d*h^2) :
    Bound h c q (C*exp (3*A*h^2)) (pull μ Z (d*h^3) f) ∧
    ∀ y, Integrable (fun z => cut f (y-Z z)) μ := by
  have mf : Measurable (cut f) := b.meas.indicator measurableSet_Ici
  have e (y : ℝ) : Integrable (fun z => cut f (y-Z z)) μ ∧
      (∫ z, cut f (y-Z z) ∂μ) ≤ C*exp (3*A*h^2)*ramp c p (h*y) := by
    rw [← neg_sq h]
    refine expect (k := -h) law hc hp b.Cnn
      (mf.comp (show Measurable (fun z => y-Z z) from measurable_const.sub mz))
      (fun _ => cut_nn b.nn _) ?_
    intro z
    by_cases a : 0 ≤ y-Z z
    · rw [cut_right a,show h*y + -h*Z z=h*(y-Z z) by ring]
      exact b.le _ a
    rw [cut_left (lt_of_not_ge a)]
    exact mul_nonneg b.Cnn (ramp_pos _ _ _).le
  refine ⟨⟨?_,fun x => cut_nn (fun _ => mul_nonneg (exp_pos _).le
    (integral_nonneg fun _ => cut_nn b.nn _)) x, mul_nonneg b.Cnn (exp_pos _).le,?_⟩,
    fun y => (e y).1⟩
  · have m : Measurable (fun p : ℝ × Ω => cut f (p.1-Z p.2)) :=
      mf.comp (measurable_fst.sub (mz.comp measurable_snd))
    exact ((show Measurable (fun y : ℝ => exp (-(d*h^3)*y)) by fun_prop).mul
      m.stronglyMeasurable.integral_prod_right'.measurable).indicator measurableSet_Ici
  · intro y hy
    rw [pull,cut_right hy]
    refine (mul_le_mul_of_nonneg_left (e y).2 (exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (damp hh hq hd c hy)
      (mul_nonneg b.Cnn (exp_pos _).le)

#print axioms Bound.forward
#print axioms Bound.reverse
end AiryODE.Smoothing
