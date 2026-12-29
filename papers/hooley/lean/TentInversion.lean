import Height

/-! Fourier inversion for probability measures using the same positive tent
kernel as the divisor-window proof. The transform convention uses cycles. -/
open MeasureTheory Filter Topology
noncomputable section
namespace DeltaLimit.Tent

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {F : ℝ → ℂ}

def spectrumOf (μ : Measure ℝ) (F : ℝ → ℂ) :=
  ∀ u, (∫ y, phase (-y) u ∂μ) = F u

lemma dilate_ct (b : ℝ) : Continuous (dilate b) :=
  ct.comp (continuous_id.mul_const _)

lemma dilate_one (b u : ℝ) : ‖dilate b u‖ ≤ 1 := by
  unfold dilate J
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (show 0 ≤ tent _ from le_max_right _ _)]
  exact max_le (sub_le_self _ (abs_nonneg _)) zero_le_one

lemma dilate_lim (u : ℝ) : Tendsto (fun b => dilate b u) atTop (𝓝 1) := by
  have ht : Tendsto (fun b : ℝ => u*b⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul u
  simpa only [dilate,Function.comp_def,show J 0 = 1 by simp [J,tent]] using (ct.tendsto _).comp ht

def smoothed (μ : Measure ℝ) (b x : ℝ) := ∫ y, invert (dilate b) (x-y) ∂μ

omit [IsProbabilityMeasure μ] in
lemma smoothed_nn {b : ℝ} (hb : 0 < b) (x : ℝ) : 0 ≤ smoothed μ b x :=
  integral_nonneg fun _ => (prob hb).nn _

lemma phase_sub (x y u : ℝ) :
    phase (x-y) u = phase x u * phase (-y) u := by
  unfold phase wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem smoothed_eq (h : spectrumOf μ F) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    smoothed μ b x = invert (fun u => F u * dilate b u) x := by
  let g (y u : ℝ) := phase (x-y) u * dilate b u
  have hg : Continuous (Function.uncurry g) := by
    have := dilate_ct b
    unfold g Function.uncurry phase wave
    fun_prop
  have hi : Integrable (Function.uncurry g) (μ.prod volume) := by
    have hi' := (integrable_const (μ := μ) (1:ℝ)).mul_prod
      (ji.comp_mul_right' (inv_ne_zero hb.ne')).norm
    refine hi'.mono' hg.aestronglyMeasurable ?_
    filter_upwards with z
    simp [Function.uncurry,g,phase,wave_one,dilate]
  have he (u : ℝ) : (∫ y, g y u ∂μ) = phase x u * (F u * dilate b u) := by
    simp_rw [g,phase_sub]
    rw [integral_mul_const, integral_const_mul,h u,mul_assoc]
  have hp : Integrable (fun y => ∫ u, g y u) μ := hi.integral_prod_left
  change (∫ y, Complex.reCLM (∫ u, g y u) ∂μ) = _
  rw [Complex.reCLM.integral_comp_comm hp,integral_integral_swap hi]
  simp_rw [he]
  rfl

lemma smoothed_le (h : spectrumOf μ F) {b : ℝ} (hb : 0 < b) (x : ℝ)
    (hm : Measurable F) (hi : Integrable F) :
    smoothed μ b x ≤ ∫ u, ‖F u‖ := by
  rw [smoothed_eq h hb]
  refine (invBound _ _).trans ?_
  have hle (u) : ‖F u * dilate b u‖ ≤ ‖F u‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (dilate_one _ _)
  have hi' : Integrable (fun u => F u * dilate b u) :=
    hi.norm.mono' (hm.mul (dilate_ct b).measurable).aestronglyMeasurable
      (Eventually.of_forall hle)
  exact integral_mono hi'.norm hi.norm hle

theorem smoothed_lim (h : spectrumOf μ F) (hm : Measurable F) (hi : Integrable F) (x : ℝ) :
    Tendsto (fun b => smoothed μ b x) atTop (𝓝 (invert F x)) := by
  have hlim : Tendsto (fun b : ℝ => ∫ u, phase x u * (F u * dilate b u)) atTop
      (𝓝 (∫ u, phase x u * F u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖F u‖)
      (Eventually.of_forall fun b => ?_) (Eventually.of_forall fun b =>
        Eventually.of_forall fun u => ?_) hi.norm (Eventually.of_forall fun u => ?_)
    · have hc : Continuous (phase x) := by unfold phase wave; fun_prop
      exact (hc.measurable.mul (hm.mul (dilate_ct b).measurable)).aestronglyMeasurable
    · rw [norm_mul, show ‖phase x u‖ = 1 from wave_one _, one_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (dilate_one _ _)
    · simpa using ((dilate_lim u).const_mul (F u)).const_mul (phase x u)
  refine (Complex.continuous_re.continuousAt.tendsto.comp hlim).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  exact (smoothed_eq h hb x).symm

theorem inverse_nn (h : spectrumOf μ F) (hm : Measurable F) (hi : Integrable F) (x : ℝ) :
    0 ≤ invert F x :=
  ge_of_tendsto (smoothed_lim h hm hi x) ((eventually_gt_atTop 0).mono fun _ hb =>
    smoothed_nn hb x)

lemma smoothed_ct (h : spectrumOf μ F) {b : ℝ} (hb : 0 < b) (hm : Measurable F) :
    Continuous (smoothed μ b) := by
  rw [show smoothed μ b = _ from funext (smoothed_eq h hb)]
  exact invCont (hm.mul (dilate_ct _).measurable)

#print axioms inverse_nn

end DeltaLimit.Tent
