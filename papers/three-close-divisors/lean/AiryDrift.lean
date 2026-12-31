import AiryGauge

/-! One-step relative bounds for the rational test under the unrestricted
reflected jump. Killing can only decrease it. -/
noncomputable section
open Real Set MeasureTheory
namespace AiryODE

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a A M B h r l b α t c w : ℝ} {Z : Ω → ℝ}

@[fun_prop] theorem continuous_gauge (hb : 0 < B) : Continuous (gauge B) := by
  unfold gauge
  apply Continuous.inv₀ (by fun_prop)
  exact fun t => ne_of_gt (by positivity)

theorem integrable_gauge (hb : 0 < B) (i : Integrable Z μ) (t h : ℝ) :
    Integrable (fun x => gauge B (t + -h*Z x)) μ := by
  apply (integrable_const (1:ℝ)).mono'
    ((continuous_gauge hb).comp_aestronglyMeasurable
      ((integrable_const t).add (i.const_mul (-h))).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (gauge_pos hb _)]
  exact gauge_le hb _

theorem gauge_expect (hb : 0 < B) (hh : 0 < h) (law : Law μ Z a A M)
    (hw : 0 ≤ w)
    (bound : ∀ u, gauge B (t+u) ≤ gauge B t *
      (1+linearTerm B t*u+c*u^2+w*|u|^3)) :
    (∫ x, gauge B (t + -h*Z x) ∂μ) ≤
      gauge B t * exp (c*(h^2*a)+w*(h^3*M)) := by
  have f (x : Ω) : (-h*Z x)^2 = h^2*Z x^2 := by ring
  have g (x : Ω) : |-h*Z x|^3 = h^3*|Z x|^3 := by
    rw [abs_mul,abs_neg,abs_of_pos hh,mul_pow]
  have i : Integrable (fun x => 1+linearTerm B t*(-h*Z x)) μ := (integrable_const (μ := μ) (1:ℝ)).add
    ((law.i.const_mul (-h)).const_mul (linearTerm B t))
  have j : Integrable (fun x => 1+linearTerm B t*(-h*Z x)+c*(h^2*Z x^2)) μ := i.add ((law.i2.const_mul (h^2)).const_mul c)
  have k : Integrable (fun x => 1+linearTerm B t*(-h*Z x)+c*(h^2*Z x^2)+w*(h^3*|Z x|^3)) μ := j.add ((law.i3.const_mul (h^3)).const_mul w)
  have u := integral_mono (integrable_gauge hb law.i t h) (k.const_mul (gauge B t))
    (fun x => by simpa only [f,g] using bound (-h*Z x))
  rw [integral_const_mul,integral_add j ((law.i3.const_mul _).const_mul _),
    integral_add i ((law.i2.const_mul _).const_mul _),
    integral_add (integrable_const _) ((law.i.const_mul _).const_mul _),
    integral_const,probReal_univ,one_smul] at u
  simp_rw [integral_const_mul,law.center,law.var,mul_zero,add_zero] at u
  refine u.trans (mul_le_mul_of_nonneg_left ?_ (gauge_pos hb _).le)
  linarith only [add_one_le_exp (c*(h^2*a)+w*(h^3*M)),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left law.third (pow_nonneg hh.le 3)) hw]

#print axioms gauge_expect
end AiryODE

namespace AiryODE

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a A M B h r l b α t c w : ℝ} {Z : Ω → ℝ}

def tiltCost (a h r t : ℝ) := a*h^2/2 * (-z*r^2-r^3*t)
def paidGauge (μ : Measure Ω) (Z : Ω → ℝ) (a h r t B : ℝ) :=
  exp (tiltCost a h r t) * ∫ x, gauge B (t + -h*Z x) ∂μ

theorem pay_gauge (hb : 0 < B) (hh : 0 < h) (law : Law μ Z a A M)
    (hw : 0 ≤ w)
    (bound : ∀ u, gauge B (t+u) ≤ gauge B t *
      (1+linearTerm B t*u+c*u^2+w*|u|^3))
    {k : ℝ} (hk : tiltCost a h r t + c*(h^2*a)+w*(h^3*M) ≤ k) :
    paidGauge μ Z a h r t B ≤ exp k * gauge B t := by
  have p := mul_le_mul_of_nonneg_left (gauge_expect hb hh law hw bound)
    (exp_pos (tiltCost a h r t)).le
  rw [mul_comm (gauge B t),← mul_assoc,← exp_add,← add_assoc] at p
  exact p.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hk) (gauge_pos hb t).le)

theorem global_gauge (hb : 0 < B) (hh : 0 < h) (law : Law μ Z a A M)
    (t r : ℝ) :
    paidGauge μ Z a h r t B ≤ exp (tiltCost a h r t+2*B*(h^2*a)) * gauge B t :=
  pay_gauge hb hh law (le_refl 0) (c := 2*B)
    (fun u => by simpa using gauge_global hb t u) (by simp)

theorem exp_short {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    exp x ≤ 1+2*x := by
  have p := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (show 0 ≤ 1+2*x by positivity)
  rw [exp_neg,← div_eq_mul_inv] at p
  apply (one_le_div (exp_pos _)).mp
  nlinarith
end AiryODE

namespace AiryODE

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a A M B h r l b α t : ℝ} {Z : Ω → ℝ}

theorem tilt_upper (ha : 0 < a) (hr : r ∈ Icc l b) (hl : 0 < l) (ht : 0 ≤ t)
    (hB : -z*b^2+4 ≤ B) (h : ℝ) :
    tiltCost a h r t ≤ a*h^2/2 * (B-4-l^3*t) := by
  have f := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hl.le.trans hr.1) hr.2 2)
    (neg_pos.mpr z_neg).le
  have g := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hr.1 3) ht
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem gauge_low (hh : 0 < h) (law : Law μ Z a A M) (ha : α ≤ a)
    (hr : r ∈ Icc l b) (hl : 0 < l) (ht : 0 ≤ t)
    (hB : -z*b^2+4 ≤ B) (small : 2*B^2*M*h ≤ α) (low : t ≤ 1/(3*B)) :
    paidGauge μ Z a h r t B ≤ exp (-α*h^2) * gauge B t := by
  have hb : 1 ≤ B := by linarith [mul_nonneg (neg_pos.mpr z_neg).le (sq_nonneg b)]
  have bp := zero_lt_one.trans_le hb
  have y := (le_div_iff₀ (by positivity : 0 < 3*B)).mp low
  have k := pow_le_pow_left₀ (by positivity) y 2
  have ap := law.pos
  apply pay_gauge bp hh law (by positivity) (gauge_local hb t)
  linarith only [tilt_upper ap hr hl ht hB h,
    mul_le_mul_of_nonneg_right k (show 0 ≤ h^2*a by positivity),
    mul_le_mul_of_nonneg_right small (sq_nonneg h),
    mul_le_mul_of_nonneg_right ha (sq_nonneg h),mul_le_mul_of_nonneg_left
      (show 2 ≤ B by linarith [mul_nonneg (neg_pos.mpr z_neg).le (sq_nonneg b)])
      (show 0 ≤ a*h^2 by positivity),
    show 0 ≤ a*h^2*l^3*t by positivity]

theorem gauge_high (hh : 0 < h) (law : Law μ Z a A M) (ha : α ≤ a)
    (hr : r ∈ Icc l b) (hl : 0 < l) (ht : 0 ≤ t)
    (hB : -z*b^2+4 ≤ B) (high : 8*B/l^3 ≤ t) :
    paidGauge μ Z a h r t B ≤ exp (-α*h^2) * gauge B t := by
  have bp : 0 < B := by linarith [mul_nonneg (neg_pos.mpr z_neg).le (sq_nonneg b)]
  have y := (div_le_iff₀ (by positivity : 0 < l^3)).mp high
  have ap := law.pos
  refine (global_gauge bp hh law t r).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (gauge_pos bp _).le)
  linarith only [tilt_upper ap hr hl ht hB h,
    mul_le_mul_of_nonneg_right y (show 0 ≤ a*h^2 by positivity),
    mul_le_mul_of_nonneg_right ha (sq_nonneg h),
    show 0 ≤ a*h^2*B by positivity,show 0 ≤ a*h^2 by positivity]

theorem gauge_mid (hh : 0 < h) (law : Law μ Z a A M)
    (hr : r ∈ Icc l b) (hl : 0 < l) (ht : 0 ≤ t)
    (hB : -z*b^2+4 ≤ B) (small : 3*B*A*h^2 ≤ 1/2) :
    paidGauge μ Z a h r t B ≤ (1+6*B*A*h^2) * gauge B t := by
  have bp : 0 < B := by linarith [mul_nonneg (neg_pos.mpr z_neg).le (sq_nonneg b)]
  have ap := law.pos
  have u := ap.trans_le law.upper
  refine (global_gauge bp hh law t r).trans (mul_le_mul_of_nonneg_right
    ((exp_le_exp.mpr ?_).trans ((exp_short (by positivity) small).trans (le_of_eq (by ring))))
    (gauge_pos bp _).le)
  linarith only [tilt_upper ap hr hl ht hB h,
    mul_le_mul_of_nonneg_right law.upper (show 0 ≤ B*h^2 by positivity),
    show 0 ≤ a*h^2*B by positivity,show 0 ≤ a*h^2 by positivity,
    show 0 ≤ a*h^2*l^3*t by positivity]

#print axioms gauge_low
#print axioms gauge_high
#print axioms gauge_mid
end AiryODE

namespace AiryODE
variable {Ω : Type*} [MeasurableSpace Ω]
  {A M B l b α : ℝ}

theorem gauge_drift (hl : 0 < l) (hb : l ≤ b) (ha : 0 < α) (hu : 0 < A)
    (hB : -z*b^2+4 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Z : Ω → ℝ) (a : ℝ), Law μ Z a A M → α ≤ a →
      ∀ h > 0, 2*B^2*M*h ≤ α → 3*B*A*h^2 ≤ 1/2 →
      ∀ r ∈ Icc l b, ∀ t ≥ 0,
        paidGauge μ Z a h r t B ≤ exp (-α*h^2) * gauge B t + C*h^2 * F (r*t) := by
  have bp : 0 < B := by linarith [mul_nonneg (neg_pos.mpr z_neg).le (sq_nonneg b)]
  obtain ⟨c,hc,cmin⟩ := compact_floor (b := b*(8*B/l^3))
    (show 0 < l*(1/(3*B)) by positivity)
  let C := (6*B*A+α)/c
  have cp : 0 < C := by unfold C;positivity
  refine ⟨C,cp,?_⟩
  intro μ inst Z a law ar h hh e s r hr t ht
  have rp := hl.trans_le hr.1
  have p := mul_nonneg (show 0 ≤ C*h^2 by positivity) (F_nonneg (mul_nonneg rp.le ht))
  rcases le_total t (1/(3*B)) with lo|lo
  · exact (gauge_low hh law ar hr hl ht hB e lo).trans (le_add_of_nonneg_right p)
  rcases le_total (8*B/l^3) t with hi|hi
  · exact (gauge_high hh law ar hr hl ht hB hi).trans (le_add_of_nonneg_right p)
  have f := cmin (r*t) ⟨mul_le_mul hr.1 lo (by positivity) rp.le,
    mul_le_mul hr.2 hi ht (hl.le.trans hb)⟩
  have q : (6*B*A+α)*h^2 ≤ C*h^2*F (r*t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ C*h^2))
    unfold C
    exact le_of_eq (by field_simp)
  refine (gauge_mid hh law hr hl ht hB s).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp (-α*h^2)) (gauge_pos bp t).le,
    mul_le_mul_of_nonneg_left (gauge_le bp t)
      (by positivity : 0 ≤ (6*B*A+α)*h^2),q]

#print axioms gauge_drift
end AiryODE
