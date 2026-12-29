import TentTest
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Measure-level inversion. Equality is first tested against all compactly
supported continuous functions and then stated for the measures themselves. -/
open MeasureTheory Filter Topology
noncomputable section
namespace DeltaLimit.Tent
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {F : ℝ → ℂ}

theorem test_density (h : spectrumOf μ F) (hm : Measurable F) (hi : Integrable F)
    {f : ℝ → ℝ} (hc : Continuous f) (hcf : HasCompactSupport f) :
    (∫ x, f x ∂μ) = ∫ x, f x * invert F x := by
  apply tendsto_nhds_unique (test_lim μ hc hcf)
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ * (∫ u, ‖F u‖))
    ?_ ?_ ((hc.integrable_of_hasCompactSupport hcf).norm.mul_const _) ?_
  · filter_upwards [eventually_gt_atTop 0] with b hb
    exact (hc.mul (smoothed_ct h hb hm)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with b hb
    filter_upwards with x
    rw [norm_mul,Real.norm_of_nonneg (smoothed_nn hb x)]
    exact mul_le_mul_of_nonneg_left (smoothed_le h hb x hm hi) (norm_nonneg _)
  · filter_upwards with x
    exact (smoothed_lim h hm hi x).const_mul _

/-- A probability measure whose Fourier transform is integrable has the
nonnegative continuous density obtained by real-part inverse Fourier integration. -/
theorem density (h : spectrumOf μ F) (hm : Measurable F) (hi : Integrable F) :
    Continuous (invert F) ∧ (∀ y, 0 ≤ invert F y) ∧
    μ = volume.withDensity (fun y => ENNReal.ofReal (invert F y)) := by
  have hn := inverse_nn h hm hi
  have hc := invCont hm
  refine ⟨hc,hn,?_⟩
  have : IsLocallyFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (invert F x)) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hc
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  refine (test_density h hm hi (f := ⇑f) f.continuous f.hasCompactSupport).trans ?_
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hn x),smul_eq_mul,mul_comm]

#print axioms density
end DeltaLimit.Tent
