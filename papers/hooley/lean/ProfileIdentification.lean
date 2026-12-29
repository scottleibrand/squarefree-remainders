import ProfileHeight
import Hooley

/-! The same constant for every width, evaluated in any realization of
the arithmetic moment law by infinite collections of pieces. -/
noncomputable section
open Filter Topology Real MeasureTheory DeltaLimit
namespace DivisorProfile

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → Space} {Y : Ω → ℝ → ℂ} {H : Ω → ℝ}

theorem identify_constant (hz : Measurable Z) (hm : ProfileLaw μ Z) (hf : Full)
    (hy : ∀ ω, Supported (Z ω) (Y ω)) (my : Measurable (fun z : Ω × ℝ => Y z.1 z.2))
    (mh : Measurable H)
    (hh : ∀ᵐ ω ∂μ, IsLUB (insert 0 (Set.range (invert (Y ω)))) (H ω)) :
    (∀ᵐ ω ∂μ, Integrable (fun u => ‖Y ω u‖)) ∧
    Integrable (fun ω => (∫ u, ‖Y ω u‖) ^ 2) μ ∧ sqInt μ H ∧
    1 / π^2 ≤ second μ H / π^2 ∧
    ∀ w : ℝ, 0 < w → Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, delta n w ^ 2) / (x*log x)) atTop
        (𝓝 (w^2 * (second μ H / π^2))) := by
  obtain ⟨hi,ha,hs,ht⟩ := height_limit hz hm hf hy my mh hh
  obtain ⟨b,c,_,hb,bc,hw⟩ := Hooley.with_bands
  have h : Tendsto b atTop (𝓝 (second μ H)) := by
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact tendsto_nhds_unique (band_limit hz hm hf hy hR) (hb R hR)
  have ce : second μ H / π^2 = c := by
    rw [tendsto_nhds_unique h bc]
    field_simp
  rw [ce]
  have h1 := hw 1 zero_lt_one
  rw [one_pow,one_mul] at h1
  exact ⟨hi,ha,hs,constant_lower h1,fun w hW =>
    Hooley.real_cutoff (fun m => ∑ n ∈ Finset.Icc 1 m, delta n w ^ 2) (hw w hW)⟩

#print axioms identify_constant
end DivisorProfile
