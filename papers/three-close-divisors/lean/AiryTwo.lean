import AiryWeight

/-! The two adjoint comparisons on the same positive vector. -/
noncomputable section
open Real MeasureTheory Set
namespace AiryODE

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {l b A M h B α C r : ℝ}

theorem aux_mean (j : Step ρ μ l b A M) (hb : 0 < B) (h x : ℝ) :
    (∫ t, aux h B (x-j.Z t) ∂μ) ≤ √h * ∫ t, gauge B (h*x + -h*j.Z t) ∂μ := by
  have i : Integrable (fun t => aux h B (x-j.Z t)) μ := by
    apply (integrable_const (√h)).mono'
      (((aux_meas hb h).comp (measurable_const.sub j.meas)).aestronglyMeasurable)
    filter_upwards with t
    rw [Real.norm_eq_abs]
    exact aux_upper hb _ _
  rw [← integral_const_mul]
  apply integral_mono i ((integrable_gauge hb j.law.i (h*x) h).const_mul _)
  intro t
  change aux h B (x-j.Z t) ≤ √h*gauge B (h*x + -h*j.Z t)
  rw [show h*x + -h*j.Z t = h*(x-j.Z t) by ring]
  rcases le_or_gt 0 (x-j.Z t) with hx|hx
  · rw [aux,cut_right hx]
  · rw [aux_zero _ _ _ hx]
    exact mul_nonneg (sqrt_nonneg _) (gauge_pos hb _).le

theorem dual_aux (j : Step ρ μ l b A M) (hb : 0 < B) (h : ℝ) (v : Space ρ)
    (x : ℝ) (hx : 0 ≤ x) (hv : 0 ≤ v x) :
    dual j h (aux h B) v x ≤ √h * paidGauge μ j.Z j.a h j.r (h*x) B * v x := by
  rw [dual,maskFn,cut_right hx,paidGauge,
    show tiltCost j.a h j.r (h*x) = j.k h/2 + -(j.charge h)*x by
      unfold tiltCost Step.k Step.charge cost;ring,exp_add]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (aux_mean j hb h x)
    (mul_nonneg (exp_pos _).le hv)) (exp_pos _).le).trans_eq ?_
  ring

variable [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]

theorem drift_integral (grid : Grid ρ) (j : Step ρ μ l b A M) (hB : 1 ≤ B)
    (hh : 0 < h) (hu : h ≤ 1) (hl : 0 < l)
    (estimate : ∀ t ≥ 0, paidGauge μ j.Z j.a h j.r t B ≤
      exp (-α*h^2) * gauge B t + C*h^2 * F (j.r*t))
    (v : Space ρ) (hv : Nonneg v) :
    pair (aux h B) (j.op hh v) ≤ exp (-α*h^2) * pair (aux h B) v +
      C*h^2 * projection h j.r v := by
  have hb := zero_lt_one.trans_le hB
  obtain ⟨D,d⟩ := domination hl
  have hf := aux_mem grid hB hh hu
  obtain ⟨i,u⟩ := duality grid j hh (aux_meas hb h) (aux_upper hb h) hf (aux_zero h B) v
  have a : Integrable (fun x => aux h B x*v x) ρ := hf.integrable_mul (Lp.memLp v)
  have z : Integrable (fun x => test h j.r x*v x) ρ :=
    (d.mem grid hl hh hu j.dil.1).integrable_mul (Lp.memLp v)
  rw [u,projection,pair,pair,← integral_const_mul,← integral_const_mul,
    ← integral_add (a.const_mul _) (z.const_mul _)]
  apply integral_mono_ae i ((a.const_mul _).add (z.const_mul _))
  filter_upwards [hv] with x vx
  change _ ≤ exp _ * (aux h B x * v x) + _ * (test h j.r x * v x)
  rcases le_or_gt 0 x with hx|hx
  · refine (dual_aux j hb h v x hx vx).trans ?_
    rw [aux,cut_right hx,test,cut_right hx,shape]
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (estimate _ (mul_nonneg hh.le hx)) (sqrt_nonneg h)) vx]
  · simp [test,aux,dual,maskFn,hx]

#print axioms dual_aux
#print axioms drift_integral
end AiryODE

namespace AiryODE.Data
variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {l b A M h B α C r s : ℝ}
  (d : Data Ω l b A M)

def mult (B : ℝ) := (1+d.D)*priceAux B l
def mass (h B : ℝ) (v : Space ρ) := d.mult B * pair (aux h B) v

theorem mult_pos (hb : 0 < B) : 0 < d.mult B :=
  mul_pos (add_pos one_pos d.dom.pos) (priceAux_pos hb _)

theorem mass_nonneg (hb : 0 < B) (h : ℝ) {v : Space ρ} (hv : Nonneg v) :
    0 ≤ d.mass h B v := by
  apply mul_nonneg (d.mult_pos hb).le
  apply integral_nonneg_of_ae
  filter_upwards [hv] with x hx
  exact mul_nonneg (aux_pos hb _ _) hx

theorem env_mass (grid : Grid ρ) (mesh : Mesh h b A) (hB : 1 ≤ B)
    (v : Space ρ) (hv : Nonneg v) : pair (env h l) v ≤ d.mass h B v := by
  have hb := zero_lt_one.trans_le hB
  rw [mass,pair,pair,← integral_const_mul]
  apply integral_mono_ae ((env_mem grid d.hl mesh.pos mesh.unit).integrable_mul (Lp.memLp v))
    (((aux_mem grid hB mesh.pos mesh.unit).integrable_mul (Lp.memLp v)).const_mul _)
  filter_upwards [hv] with x hx
  simp only [Pi.mul_apply]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((env_aux d.hl hb mesh.pos x).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (priceAux_pos hb l).le
      (le_add_of_nonneg_right d.dom.pos.le)) (aux_pos hb h x))) hx

theorem moment_mass (grid : Grid ρ) (mesh : Mesh h b A) (hB : 1 ≤ B)
    (hr : l ≤ r) (v : Space ρ) (hv : Nonneg v) :
    (∫ x, exp (weightFn h l x)*(test h r x*v x) ∂ρ) ≤ d.mass h B v := by
  have hb := zero_lt_one.trans_le hB
  rw [mass,pair,← integral_const_mul]
  apply integral_mono_ae (integrable_weighted d.dom grid d.hl mesh.pos mesh.unit hr v)
    (((aux_mem grid hB mesh.pos mesh.unit).integrable_mul (Lp.memLp v)).const_mul _)
  filter_upwards [hv] with x hx
  simp only [Pi.mul_apply]
  rw [← mul_assoc,← mul_assoc (d.mult _)]
  have u := mul_le_mul_of_nonneg_left (env_aux d.hl hb mesh.pos x) d.dom.pos.le
  rw [← mul_assoc] at u
  exact mul_le_mul_of_nonneg_right (((d.dom.control h mesh.pos r hr x).trans u).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le)
      (priceAux_pos hb l).le) (aux_pos hb h x))) hx

theorem transfer (grid : Grid ρ) (mesh : Mesh h b A) (hB : 1 ≤ B)
    (hr : r ∈ Icc l b) (hs : s ∈ Icc l b) (v : Space ρ) (hv : Nonneg v)
    {q q' : ℝ} (hq : 0 ≤ q) (jump : q' = q*exp (d.L*|s-r|))
    (floor : d.mass h B v ≤ exp q * projection h r v) :
    exp q * projection h r v ≤ exp q' * projection h s v := by
  have h0 : 0 ≤ exp q * projection h r v :=
    (d.mass_nonneg (zero_lt_one.trans_le hB) h hv).trans floor
  have e := NoGap.switchTest (Y := weightFn h l) (q := q)
    (f := fun x => test h r x*v x) (g := fun x => test h s x*v x)
    ((d.dom.mem grid d.hl mesh.pos mesh.unit hr.1).integrable_mul (Lp.memLp v))
    ((d.dom.mem grid d.hl mesh.pos mesh.unit hs.1).integrable_mul (Lp.memLp v))
    (integrable_weighted d.dom grid d.hl mesh.pos mesh.unit hr.1 v)
    (by filter_upwards [hv] with x hx
        exact mul_nonneg (test_pos mesh.pos.le (d.hl.le.trans hr.1) x) hx)
    (mul_nonneg d.Lpos.le (abs_nonneg (s-r)))
    ((d.moment_mass grid mesh hB hr.1 v hv).trans floor)
    (by filter_upwards [hv] with x hx
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (d.ratio h mesh.pos r hr s hs x) hx)
    (by rw [mul_right_comm,← exp_add,add_neg_cancel,exp_zero,one_mul];exact le_rfl)
  have y : (1+d.L*|s-r|)*q ≤ q' := by
    rw [jump,mul_comm _ (exp _)]
    exact mul_le_mul_of_nonneg_right (by rw [add_comm];exact add_one_le_exp _) hq
  have a := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg y)) h0).trans e
  rw [exp_neg,← div_eq_mul_inv, div_le_iff₀ (exp_pos _),mul_comm _ (exp q')] at a
  exact a

#print axioms moment_mass
#print axioms transfer
end AiryODE.Data

namespace AiryODE.Data
variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]
  {l b A M h B α C : ℝ} (d : Data Ω l b A M)

theorem mass_lower (grid : Grid ρ) (j : Step ρ μ l b A M) (mesh : Mesh h b A)
    (hB : 1 ≤ B) (v : Space ρ) (hv : Nonneg v) :
    projection h j.r v - d.C*h^3 * d.mass h B v ≤ projection h j.r (j.op mesh.pos v) :=
  (sub_le_sub_left (mul_le_mul_of_nonneg_left (d.env_mass grid mesh hB v hv)
    (show 0 ≤ d.C*h^3 by have := d.Cpos; have := mesh.pos; positivity)) _).trans
    (adjoint_env grid j mesh.pos mesh.unit d.hl (d.estimate μ j.Z j.a j.law h mesh j.r j.dil) v hv)

theorem mass_upper (grid : Grid ρ) (j : Step ρ μ l b A M) (mesh : Mesh h b A)
    (hB : 1 ≤ B)
    (estimate : ∀ t ≥ 0, paidGauge μ j.Z j.a h j.r t B ≤
      exp (-α*h^2) * gauge B t + C*h^2 * F (j.r*t))
    (v : Space ρ) (hv : Nonneg v) :
    d.mass h B (j.op mesh.pos v) ≤ exp (-α*h^2) * d.mass h B v +
      d.mult B*C*h^2 * projection h j.r v := by
  unfold mass
  linarith only [mul_le_mul_of_nonneg_left
    (drift_integral grid j hB mesh.pos mesh.unit d.hl estimate v hv)
    (d.mult_pos (zero_lt_one.trans_le hB)).le]

#print axioms mass_lower
#print axioms mass_upper
end AiryODE.Data
