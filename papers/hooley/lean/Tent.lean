import Divisors
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open MeasureTheory Filter Topology FourierTransform Set
noncomputable section
namespace DeltaLimit.Tent

def tent (t : ℝ) := max (1-|t|) 0
def J (t : ℝ) : ℂ := tent t
lemma ct : Continuous J := by unfold J tent; fun_prop
lemma outside {x : ℝ} (h : 1 ≤ |x|) : J x = 0 := by
  simp [J, tent, max_eq_right (sub_nonpos.mpr h)]
lemma ji : Integrable J := by
  apply ct.integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1:ℝ)) (b := 1)) ?_
  intro x hx
  exact outside (le_of_not_gt (fun h => hx (Ioo_subset_Icc_self (abs_lt.mp h))))

lemma phase_integral (y : ℝ) : 𝓕 J y = ∫ u, phase (-y) u * J u := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  unfold phase wave
  dsimp only
  rw [smul_eq_mul]
  congr 2
  push_cast
  ring

lemma realF (y : ℝ) : (↑(𝓕 J y).re : ℂ) = 𝓕 J y := by
  rw [← Complex.conj_eq_iff_re, phase_integral, ← integral_conj,
    ← integral_neg_eq_self (fun u => phase (-y) u * J u) volume]
  apply integral_congr_ae
  filter_upwards with u
  simp [phase, wave, J, tent, ← Complex.exp_conj]
  left; rw [map_ofNat]

lemma formula (y : ℝ) (h : y ≠ 0) :
    (𝓕 J y).re = 2*(1-Real.cos (2*Real.pi*y))/(2*Real.pi*y)^2 := by
  let a := 2*Real.pi*y
  have ha : a ≠ 0 := by unfold a; positivity
  let g := fun u => Real.cos (a*u) * tent u
  have gc : Continuous g := by unfold g tent; fun_prop
  have h1 : (𝓕 J y).re = ∫ u, g u := by
    rw [phase_integral]
    have hi := phaseInt ct.measurable ji.norm (-y)
    change RCLike.re (K := ℂ) (∫ u, phase (-y) u * J u) = _
    rw [← integral_re hi]
    apply integral_congr_ae
    filter_upwards with u
    change (phase (-y) u * J u).re = _
    unfold phase wave J g
    rw [Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re,
      mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
      show 2*Real.pi*u*(-y) = -(a*u) by unfold a; ring, Real.cos_neg]
  have h2 : Function.support g ⊆ Ioc (-1) 1 := by
    intro t ht
    have ht1 : |t| < 1 := by
      by_contra! bad
      exact ht (by simp [g,tent,max_eq_right (sub_nonpos.mpr bad)])
    exact Ioo_subset_Ioc_self (abs_lt.mp ht1)
  have h3 : (∫ u in (-1:ℝ)..0, g u) = ∫ u in (0:ℝ)..1, g u := by
    have hg : (fun t => g (-t)) = g := by ext t; simp [g,tent]
    simpa only [hg,neg_zero] using (intervalIntegral.integral_comp_neg g (a := 0) (b := 1)).symm
  have h4 : (∫ u in (0:ℝ)..1, g u) = (1-Real.cos a)/a^2 := by
    let F := fun t => ((1-t)*a*Real.sin (a*t) - Real.cos (a*t))/a^2
    have hF (t) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt F (g t) t := by
      rw [uIcc_of_le zero_le_one] at ht
      have hd := (hasDerivAt_id' t).const_mul a
      have hb := (((((hasDerivAt_id' t).const_sub 1).mul_const a).mul hd.sin).sub
        hd.cos).div_const (a^2)
      convert hb using 1
      unfold g tent
      rw [abs_of_nonneg ht.1,max_eq_left (sub_nonneg.mpr ht.2)]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (gc.intervalIntegrable _ _)]
    simp [F]
    ring
  rw [h1, ← intervalIntegral.integral_eq_integral_of_support_subset h2,
    ← intervalIntegral.integral_add_adjacent_intervals (gc.intervalIntegrable _ 0)
      (gc.intervalIntegrable 0 _),h3,h4]
  unfold a
  ring

lemma posF (y : ℝ) : 0 ≤ (𝓕 J y).re := by
  by_cases h : y = 0
  · rw [h,phase_integral]
    simp only [phase,wave,neg_zero,mul_zero,Complex.ofReal_zero,Complex.exp_zero,one_mul]
    change 0 ≤ RCLike.re (K := ℂ) (∫ u, J u)
    rw [← integral_re ji]
    exact integral_nonneg fun u => le_max_right _ _
  rw [formula y h]
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))
    (sq_nonneg _)

lemma fi : Integrable (𝓕 J) := by
  let C := ∫ u, ‖J u‖
  have hc : 0 ≤ C := integral_nonneg fun u => norm_nonneg _
  have hf (y) : ‖𝓕 J y‖ ≤ C := by
    rw [phase_integral]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_mul,phase,wave_one,one_mul]
    exact le_rfl
  refine (integrable_inv_one_add_sq.const_mul (2*(C+1))).mono'
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ ji).aestronglyMeasurable ?_
  filter_upwards with y
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_or_gt (y^2) 1 with hs|hs
  · nlinarith [hf y, norm_nonneg (𝓕 J y)]
  have h : y ≠ 0 := by intro he; norm_num [he] at hs
  have h1 : ‖𝓕 J y‖ = (𝓕 J y).re := by
    exact (congrArg norm (realF y)).symm.trans (by
      rw [Complex.norm_real, Real.norm_of_nonneg (posF y)])
  have h2 : ‖𝓕 J y‖ * y^2 ≤ 1 := by
    rw [h1,formula y h,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hπ : 1 ≤ Real.pi^2 := by nlinarith [Real.two_le_pi]
    nlinarith [mul_le_mul_of_nonneg_right hπ (sq_nonneg y),
      mul_le_mul_of_nonneg_right (Real.neg_one_le_cos (2*Real.pi*y)) (sq_nonneg y)]
  nlinarith [hf y]

lemma identify (y : ℝ) : invert J y = (𝓕 J (-y)).re := by
  simp only [invert, phase_integral, neg_neg]

lemma noise : Cloud.Noise (invert J) := by
  refine ⟨fun z => by rw [identify]; apply posF, ?_, ?_⟩
  · simp_rw [show invert J = fun z => (𝓕 J (-z)).re from funext identify]
    exact fi.comp_neg.re
  · have h := congrFun (ct.fourier_fourierInv_eq ji fi) 0
    rw [Real.fourier_real_eq_integral_exp_smul] at h
    simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul] at h
    change (∫ z, 𝓕⁻ J z) = J 0 at h
    simp_rw [Real.fourierInv_eq_fourier_neg] at h
    rw [show invert J = fun z => (𝓕 J (-z)).re from funext identify]
    change (∫ z, RCLike.re (K := ℂ) (𝓕 J (-z))) = 1
    rw [integral_re fi.comp_neg,h]
    simp [J,tent]
end DeltaLimit.Tent
