import TentInversion

/-! The probability measure recovered by the approximate identity. -/
open MeasureTheory Filter Topology
noncomputable section
namespace DeltaLimit.Tent

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma shifted_int {b : ℝ} (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ => invert (dilate b) (p.2 - p.1)) (μ.prod volume) := by
  have hm : Continuous (fun p : ℝ × ℝ => invert (dilate b) (p.2 - p.1)) :=
    (invCont (dilate_ct b).measurable).comp
      (continuous_snd.sub continuous_fst : Continuous (fun p : ℝ × ℝ => p.2-p.1))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall (fun y => (prob hb).int.comp_sub_right y),?_⟩
  simp_rw [Real.norm_of_nonneg ((prob hb).nn _),integral_sub_right_eq_self]
  exact integrable_const _

lemma shift_scale {b : ℝ} (hb : 0 < b) (f : ℝ → ℝ) (y : ℝ) :
    (∫ x, f x * invert (dilate b) (x-y)) =
      ∫ z, f (z*b⁻¹+y) * invert J z := by
  let g (z : ℝ) := f (z*b⁻¹+y) * invert J z
  have h (x : ℝ) : f (x+y) * invert (dilate b) (x+y-y) = b * g (x*b) := by
    rw [add_sub_cancel_right,scale hb]
    unfold g
    rw [mul_inv_cancel_right₀ hb.ne']
    ring
  rw [← integral_add_right_eq_self (fun x => f x * invert (dilate b) (x-y)) y]
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_mul_right g b, abs_of_pos (inv_pos.mpr hb),
    smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hb.ne',one_mul]

def translated (f : ℝ → ℝ) (b : ℝ) (p : ℝ × ℝ) :=
  f (p.2*b⁻¹+p.1) * invert J p.2

lemma translated_ct {f : ℝ → ℝ} (hc : Continuous f) (b : ℝ) :
    Continuous (translated f b) :=
  (hc.comp ((continuous_snd.mul_const _).add continuous_fst)).mul
    ((invCont ct.measurable).comp continuous_snd)

lemma noise_int : Integrable (fun p : ℝ × ℝ => invert J p.2) (μ.prod volume) := by
  simpa only [one_mul] using (integrable_const (μ := μ) (1:ℝ)).mul_prod noise.int

lemma test_formula (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ} (hb : 0 < b)
    {f : ℝ → ℝ} (hc : Continuous f) {M : ℝ} (hm : ∀ y, ‖f y‖ ≤ M) :
    (∫ x, f x * smoothed μ b x) = ∫ p, translated f b p ∂μ.prod volume := by
  have hj : Integrable (Function.uncurry (fun y x => f x * invert (dilate b) (x-y)))
      (μ.prod volume) :=
    (shifted_int hb).bdd_mul (hc.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => hm p.2)
  have ht : Integrable (translated f b) (μ.prod volume) :=
    noise_int.bdd_mul
      (hc.comp ((continuous_snd.mul_const _).add continuous_fst)).aestronglyMeasurable
        (Eventually.of_forall fun _ => hm _)
  rw [integral_prod _ ht]
  simp_rw [smoothed,← integral_const_mul]
  rw [← integral_integral_swap hj]
  exact integral_congr_ae (Eventually.of_forall (shift_scale hb f))

theorem test_lim (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hc : Continuous f) (hcf : HasCompactSupport f) :
    Tendsto (fun b => ∫ x, f x * smoothed μ b x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  obtain ⟨M,hM⟩ := hcf.exists_bound_of_continuous hc
  have h : Tendsto (fun b => ∫ p, translated f b p ∂μ.prod volume) atTop
      (𝓝 (∫ p, f p.1 * invert J p.2 ∂μ.prod volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => M * ‖invert J p.2‖)
      (Eventually.of_forall fun b => (translated_ct hc b).aestronglyMeasurable)
      (Eventually.of_forall fun b => Eventually.of_forall fun p => ?_)
      (noise_int.norm.const_mul M) (Eventually.of_forall fun p => ?_)
    · rw [translated,norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · have h : Tendsto (fun b : ℝ => p.2*b⁻¹+p.1) atTop (𝓝 p.1) := by
        simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul p.2).add_const p.1
      exact ((hc.tendsto _).comp h).mul_const _
  rw [integral_prod_mul,noise.prob,mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  exact (test_formula μ hb hc hM).symm
end DeltaLimit.Tent
