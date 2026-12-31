import AiryMean
import AiryRatio

/-! Fixed-profile adjoint estimate with a single constant for every jump law. -/
noncomputable section
open Real Set MeasureTheory
namespace AiryODE

variable {Ω : Type*} [MeasurableSpace Ω]

structure Law (μ : Measure Ω) (Z : Ω → ℝ) (a A M : ℝ) : Prop where
  pos : 0 < a
  upper : a ≤ A
  i : Integrable Z μ
  i2 : Integrable (fun x => Z x^2) μ
  i3 : Integrable (fun x => |Z x|^3) μ
  center : (∫ x, Z x ∂μ) = 0
  var : (∫ x, Z x^2 ∂μ) = a
  third : (∫ x, |Z x|^3 ∂μ) ≤ M

def adj (μ : Measure Ω) (Z : Ω → ℝ) (a s t : ℝ) :=
  exp (-(s^2*a/2*(z+t))) * ∫ x, killed (t + -s*Z x) ∂μ

theorem adjoint {A M : ℝ} (ha : 0 < A) (hm : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Z : Ω → ℝ) (a : ℝ), Law μ Z a A M →
      ∀ s ∈ Icc (0:ℝ) 1, -1 ≤ s^2*a/2*z →
      ∀ t ≥ 0, F t - C*s^3*exp (-t) ≤ adj μ Z a s t := by
  obtain ⟨C,hc,c⟩ := killed_taylor
  obtain ⟨D,hd,d⟩ := potential_tail
  refine ⟨A^2*D+exp 1*C*M,by positivity,?_⟩
  intro μ inst Z a law s hs hz t ht
  have h0 := hs.1
  have ht' : -1 ≤ s^2*a/2*(z+t) := hz.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) (by have := law.pos; positivity))
  have q := scaled_mean (c t ht) hc.le h0 law.i law.i2 law.i3 law.center law.var law.third
  have cc := cancel (F_nonneg ht) ht' (by positivity) q
  have v : (s^2*a/2)^2 ≤ s^3*A^2 := by
    have f := pow_le_pow_left₀ law.pos.le law.upper 2
    have h := mul_le_mul_of_nonneg_right hs.2
      (mul_nonneg (pow_nonneg h0 3) (sq_nonneg a))
    linarith only [h, mul_le_mul_of_nonneg_left f (pow_nonneg h0 3),
      mul_nonneg (pow_nonneg h0 3) (sq_nonneg a)]
  have p := mul_le_mul v (d t ht) (mul_nonneg (sq_nonneg _) (F_nonneg ht)) (by positivity)
  unfold adj
  linarith only [cc,p]

#print axioms adjoint

-- h=1/H. The profile is not renormalized separately on a sampled lattice.
def shape (h r x : ℝ) := √h * F (r*(h*x))
def envelopeFn (h l x : ℝ) := √h * exp (-(l*(h*x)))
def adjShape (h r : ℝ) (μ : Measure Ω) (Z : Ω → ℝ) (a x : ℝ) :=
  √h * adj μ Z a (r*h) (r*(h*x))

@[fun_prop] theorem cShape (h r : ℝ) : Continuous (shape h r) := by
  unfold shape; fun_prop
@[fun_prop] theorem cEnv (h l : ℝ) : Continuous (envelopeFn h l) := by
  unfold envelopeFn; fun_prop
@[fun_prop] theorem cWeight (l : ℝ) : Continuous (weight l) := by
  unfold weight; fun_prop

theorem shape_nn {h r x : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ r) (hx : 0 ≤ x) :
    0 ≤ shape h r x :=
  mul_nonneg (sqrt_nonneg _) (F_nonneg (mul_nonneg hr (mul_nonneg hh hx)))

theorem env_nn (h l x : ℝ) : 0 ≤ envelopeFn h l x :=
  mul_nonneg (sqrt_nonneg _) (exp_pos _).le

structure Mesh (h b A : ℝ) : Prop where
  pos : 0 < h
  unit : h ≤ 1
  small : b*h ≤ 1
  energy : (b*h)^2 * A/2 * (-z) ≤ 1

theorem eventually_mesh (b A : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Ioc (0:ℝ) δ, Mesh h b A := by
  have c : Continuous (fun t : ℝ => max (b*t) ((b*t)^2*A/2*(-z))) := by fun_prop
  obtain ⟨d,hd,v⟩ := Metric.eventually_nhds_iff.mp (c.continuousAt (x := 0) |>.eventually
    (gt_mem_nhds (a := (1:ℝ)) (by norm_num)))
  refine ⟨min 1 (d/2),by positivity,?_⟩
  intro h hh
  have u := le_min_iff.mp hh.2
  have p := v (show dist h 0 < d by rw [Real.dist_eq,sub_zero,abs_of_pos hh.1];linarith [u.2])
  exact ⟨hh.1,u.1,(max_le_iff.mp (le_of_lt p)).1,(max_le_iff.mp (le_of_lt p)).2⟩

theorem adjShape_estimate {l b A M : ℝ} (hl : 0 < l) (hlb : l ≤ b)
    (ha : 0 < A) (hm : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Z : Ω → ℝ) (a : ℝ), Law μ Z a A M →
      ∀ (h : ℝ), Mesh h b A → ∀ r ∈ Icc l b, ∀ x ≥ 0,
      shape h r x - C*h^3*envelopeFn h l x ≤ adjShape h r μ Z a x := by
  obtain ⟨C,hc,g⟩ := adjoint (Ω := Ω) ha hm
  have hb := hl.trans_le hlb
  refine ⟨C*b^3,by positivity,?_⟩
  intro μ inst Z a law h mesh r hr x hx
  have hh := mesh.pos
  have hp := hl.trans_le hr.1
  have rb := mul_le_mul_of_nonneg_right hr.2 hh.le
  have z0 : -1 ≤ (r*h)^2*a/2*z := by
    have e := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by positivity) rb 2) law.upper law.pos.le
        (by positivity)) (show (0:ℝ) ≤ 2 by norm_num)) (neg_pos.mpr z_neg).le
    linarith only [e,mesh.energy]
  have j := g μ Z a law (r*h) ⟨by positivity,rb.trans mesh.small⟩ z0 (r*(h*x)) (by positivity)
  have d : C*(r*h)^3*exp (-(r*(h*x))) ≤ C*(b*h)^3*exp (-(l*(h*x))) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) rb 3) hc.le)
      _ (exp_pos _).le (by positivity)
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hr.1 (by positivity)))
  unfold adjShape shape envelopeFn
  linarith only [mul_le_mul_of_nonneg_left j (sqrt_nonneg h),
    mul_le_mul_of_nonneg_left d (sqrt_nonneg h)]

#print axioms eventually_mesh
#print axioms adjShape_estimate
end AiryODE
