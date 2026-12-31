import AiryProduct

/-! Exact adjoint pairing by translation and Fubini, followed by a
third-order bound for the actual backward operator. -/
noncomputable section
open Real MeasureTheory Set
open scoped RealInnerProductSpace
namespace AiryODE
variable {ρ : Measure ℝ} {h r l b A M : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem pair_scaled (f : ℝ → ℝ) (v : Space ρ) (a : ℝ) :
    pair f (a • v) = a * pair f v := by
  rw [pair,pair,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a v] with x hx
  rw [hx,Pi.smul_apply,smul_eq_mul]
  ring

theorem pair_cut (f : ℝ → ℝ) (hf : ∀ x < 0, f x = 0) (v : Space ρ) :
    pair f (mask (le_refl (0:ℝ)) v) = pair f v := by
  unfold pair
  apply integral_congr_ae
  filter_upwards [mask_ae (le_refl (0:ℝ)) v] with x hx
  rw [hx,maskFn]
  rcases le_or_gt 0 x with h|h
  · simp [h]
  · simp [hf x h]

theorem pair_shift (f : ℝ → ℝ) {z : ℝ} (p : MeasurePreserving (fun x => x+z) ρ ρ)
    {d : ℝ} (hd : 0 ≤ d) (v : Space ρ) :
    pair f (shift p (mask hd v)) = ∫ x, f (x-z) * maskFn d v x ∂ρ := by
  unfold pair
  rw [← p.integral_comp (Homeomorph.addRight z).measurableEmbedding
    (fun x => f (x-z)*maskFn d v x)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving (mask hd v) p,
    p.quasiMeasurePreserving.ae (mask_ae hd v)] with x hx a
  unfold shift
  change f x * (Lp.compMeasurePreserving _ p (mask hd v)) x = f (x+z-z)*maskFn d v (x+z)
  rw [add_sub_cancel_right,hx,Function.comp_apply,a]

theorem maskL1 (grid : Grid ρ) {d : ℝ} (hd : 0 < d) (v : Space ρ) :
    Integrable (maskFn d v) ρ := by
  have e : maskFn d v = fun x => env 1 d x * v x := by
    funext x
    rcases le_or_gt 0 x with hx|hx
    · simp [maskFn,env,envelopeFn,hx]
    · simp [maskFn,env,hx]
  rw [e]
  exact (env_mem grid hd one_pos le_rfl).integrable_mul (Lp.memLp v)

variable [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]

omit [ρ.InnerRegularCompactLTTop] in
theorem dual_integrable (grid : Grid ρ) (j : Step ρ μ l b A M) (hh : 0 < h)
    {f : ℝ → ℝ} (mf : Measurable f) {C : ℝ} (bd : ∀ x, |f x| ≤ C) (v : Space ρ) :
    Integrable (fun q : Ω × ℝ => f (q.2-j.Z q.1)*maskFn (j.charge h) v q.2) (μ.prod ρ) := by
  have meas : Measurable (fun q : Ω × ℝ => f (q.2-j.Z q.1)) :=
    mf.comp (measurable_snd.sub (j.meas.comp measurable_fst))
  have i := (maskL1 grid (j.charge_pos hh) v).comp_snd μ
  apply (i.abs.const_mul C).mono' (meas.aestronglyMeasurable.mul i.aestronglyMeasurable)
  filter_upwards with q
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right (bd _) (abs_nonneg _)

def dual (j : Step ρ μ l b A M) (h : ℝ) (f : ℝ → ℝ) (v : Space ρ) (x : ℝ) :=
  exp (j.k h/2) * ((∫ t, f (x-j.Z t) ∂μ) * maskFn (j.charge h) v x)

theorem duality (grid : Grid ρ) (j : Step ρ μ l b A M) (hh : 0 < h)
    {f : ℝ → ℝ} (mf : Measurable f) {C : ℝ} (bd : ∀ x, |f x| ≤ C)
    (hf : MemLp f 2 ρ) (zero : ∀ x < 0, f x = 0) (v : Space ρ) :
    Integrable (dual j h f v) ρ ∧ pair f (j.op hh v) = ∫ x, dual j h f v x ∂ρ := by
  let q := fun t x => f (x-j.Z t)*maskFn (j.charge h) v x
  have i := dual_integrable grid j hh mf bd v
  have e (x : ℝ) : dual j h f v x = exp (j.k h/2)*(∫ t, q t x ∂μ) := by
    rw [dual,← integral_mul_const]
  constructor
  · simp_rw [show dual j h f v = _ from funext e]
    exact i.integral_prod_right.const_mul _
  · let w := mask (j.charge_pos hh).le v
    change pair f (exp (j.k h/2) • mask (le_refl 0)
      (∫ t, shift (j.preserves t) w ∂μ)) = _
    rw [pair_scaled,pair_cut _ zero,← inner_pair hf,← integral_inner (shift_int j.law.i j.preserves w)]
    simp_rw [inner_pair hf,show ∀ t, pair f (shift (j.preserves t) w) = ∫ x, q t x ∂ρ from
      fun t => pair_shift f (j.preserves t) (j.charge_pos hh).le v, e]
    rw [integral_integral_swap (f := q) i,integral_const_mul]

#print axioms duality

theorem test_formula (hh : 0 < h) (hr : 0 < r) (x : ℝ) :
    test h r x = √h*killed (r*(h*x)) := by
  unfold test
  rcases le_or_gt 0 x with hx|hx
  · rw [cut_right hx,killed,ite_eq_left (by positivity)];rfl
  · rw [cut_left hx,killed,ite_eq_right
      (not_le.mpr (mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg hh hx))),mul_zero]

theorem test_bounded (hh : 0 < h) (hr : 0 < r) :
    ∃ C : ℝ, ∀ x, |test h r x| ≤ C := by
  obtain ⟨C,_,c⟩ := killed_bound
  refine ⟨√h*C, fun x => ?_⟩
  rw [test_formula hh hr,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (c _) (sqrt_nonneg h)

omit [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] in
theorem dual_shape (j : Step ρ μ l b A M) (hh : 0 < h) (v : Space ρ)
    (x : ℝ) (hx : 0 ≤ x) :
    dual j h (test h j.r) v x = adjShape h j.r μ j.Z j.a x * v x := by
  have e (t : Ω) : test h j.r (x-j.Z t) =
      √h*killed (j.r*(h*x) + -(j.r*h)*j.Z t) := by
    rw [test_formula hh j.pos]
    congr 2
    ring
  unfold dual
  simp_rw [e]
  rw [integral_const_mul,maskFn,cut_right hx,adjShape,adj,
    show -((j.r*h)^2*j.a/2*(z+j.r*(h*x))) = j.k h/2 + -(j.charge h)*x by
      unfold Step.k Step.charge cost;ring,exp_add]
  ring

theorem adjoint_env {C : ℝ} (grid : Grid ρ) (j : Step ρ μ l b A M)
    (hh : 0 < h) (hu : h ≤ 1) (hl : 0 < l)
    (estimate : ∀ x ≥ 0, shape h j.r x - C*h^3*envelopeFn h l x ≤ adjShape h j.r μ j.Z j.a x)
    (v : Space ρ) (hv : Nonneg v) :
    projection h j.r v - C*h^3*pair (env h l) v ≤ projection h j.r (j.op hh v) := by
  obtain ⟨D,d⟩ := domination hl
  have hf := d.mem grid hl hh hu j.dil.1
  obtain ⟨B,bnd⟩ := test_bounded hh j.pos
  obtain ⟨i,f⟩ := duality grid j hh (test_meas h j.r) bnd hf (fun x hx => cut_left hx _) v
  have a : Integrable (fun x => test h j.r x*v x) ρ := hf.integrable_mul (Lp.memLp v)
  have z : Integrable (fun x => env h l x*v x) ρ := (env_mem grid hl hh hu).integrable_mul (Lp.memLp v)
  unfold projection
  rw [f]
  rw [pair,pair,← integral_const_mul,← integral_sub a (z.const_mul _)]
  apply integral_mono_ae (a.sub (z.const_mul _)) i
  filter_upwards [hv] with x vx
  change test h j.r x*v x - C*h^3*(env h l x*v x) ≤ _
  rcases le_or_gt 0 x with hx|hx
  · rw [dual_shape j hh v x hx,test,env,cut_right hx,cut_right hx]
    linarith only [mul_le_mul_of_nonneg_right (estimate x hx) vx]
  · simp [test,env,dual,maskFn,hx]

theorem adjoint_integral {C : ℝ} (grid : Grid ρ) (j : Step ρ μ l b A M)
    (hh : 0 < h) (hu : h ≤ 1) (hl : 0 < l) (hc : 0 ≤ C)
    (estimate : ∀ x ≥ 0, shape h j.r x - C*h^3*envelopeFn h l x ≤ adjShape h j.r μ j.Z j.a x)
    (v : Space ρ) (hv : Nonneg v) :
    projection h j.r v - C*h^3*(price l*‖v‖) ≤ projection h j.r (j.op hh v) := by
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (env_pair grid hl hh hu v)
    (show 0 ≤ C*h^3 by positivity)) _).trans
    (adjoint_env grid j hh hu hl estimate v hv)

#print axioms adjoint_env
#print axioms adjoint_integral
end AiryODE

namespace AiryODE
/-- Constants are chosen before the mesh, step laws and spatial measure. -/
structure Data (Ω : Type*) [MeasurableSpace Ω] (l b A M : ℝ) where
  hl : 0 < l
  hlb : l ≤ b
  ha : 0 < A
  hm : 0 ≤ M
  D : ℝ
  dom : Dom l D
  L : ℝ
  Lpos : 0 < L
  ratio : ∀ h > 0, ∀ r ∈ Icc l b, ∀ s ∈ Icc l b,
    ∀ x, exp (-(L* |s-r|)*weightFn h l x)*test h r x ≤ test h s x
  C : ℝ
  Cpos : 0 < C
  estimate : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ) (a : ℝ),
    Law μ Z a A M → ∀ h, Mesh h b A → ∀ r ∈ Icc l b, ∀ x ≥ 0,
      shape h r x - C*h^3*envelopeFn h l x ≤ adjShape h r μ Z a x

variable {Ω : Type*} [MeasurableSpace Ω] {l b A M : ℝ}
theorem data_exists (hl : 0 < l) (hlb : l ≤ b) (ha : 0 < A) (hm : 0 ≤ M) :
    Nonempty (Data Ω l b A M) := by
  obtain ⟨D,d⟩ := domination hl
  obtain ⟨L,p,q⟩ := compare_dilations hl hlb
  obtain ⟨C,c,j⟩ := adjShape_estimate (Ω := Ω) hl hlb ha hm
  exact ⟨⟨hl,hlb,ha,hm,D,d,L,p,q,C,c,j⟩⟩

theorem Data.adjoint {ρ : Measure ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] {h : ℝ}
    (d : Data Ω l b A M) (grid : Grid ρ) (j : Step ρ μ l b A M)
    (mesh : Mesh h b A) (v : Space ρ) (hv : Nonneg v) :
    projection h j.r v - d.C*h^3*(price l*‖v‖) ≤ projection h j.r (j.op mesh.pos v) :=
  adjoint_integral grid j mesh.pos mesh.unit d.hl d.Cpos.le
    (d.estimate μ j.Z j.a j.law h mesh j.r j.dil) v hv

#print axioms data_exists
#print axioms Data.adjoint
end AiryODE
