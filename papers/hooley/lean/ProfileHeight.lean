import ProfilePair
import ProfileTail

/-! Absolute integrability and the mean-square height in the limiting law. -/
noncomputable section
open Filter Topology Real MeasureTheory DeltaLimit
namespace DivisorProfile

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → Space} {Y : Ω → ℝ → ℂ} {H : Ω → ℝ}

lemma inverse_dominates {f : ℝ → ℂ} {z : ℝ}
    (h : IsLUB (insert 0 (Set.range (invert f))) z) :
    0 ≤ z ∧ z ≤ ∫ u, ‖f u‖ := by
  refine ⟨h.1 (Set.mem_insert _ _),h.2 ?_⟩
  rintro _ (rfl|⟨y,rfl⟩)
  · exact integral_nonneg fun _ => norm_nonneg _
  exact invBound _ y

theorem height_limit (hz : Measurable Z) (hm : ProfileLaw μ Z) (hf : Full)
    (hy : ∀ ω, Supported (Z ω) (Y ω)) (my : Measurable (fun z : Ω × ℝ => Y z.1 z.2))
    (mh : Measurable H)
    (hh : ∀ᵐ ω ∂μ, IsLUB (insert 0 (Set.range (invert (Y ω)))) (H ω)) :
    (∀ᵐ ω ∂μ, Integrable (fun u => ‖Y ω u‖)) ∧
    Integrable (fun ω => (∫ u, ‖Y ω u‖) ^ 2) μ ∧ sqInt μ H ∧
    Tendsto (fun R : ℝ => ∫ ω, peak R (Y ω) ^ 2 ∂μ) atTop (𝓝 (second μ H)) := by
  obtain ⟨C,_,h⟩ := global_pair hz hm hf hy my
  have k := kernel_int.const_mul C
  have paths : ∀ᵐ ω ∂μ, Integrable (fun u => ‖Y ω u‖) := h.paths k
  have m : Integrable (fun ω => (∫ u, ‖Y ω u‖) ^ 2) μ := h.sq k
  refine ⟨paths,m,?_,?_⟩
  · apply m.mono' (mh.pow_const 2).aestronglyMeasurable
    filter_upwards [hh] with ω hω
    obtain ⟨a,b⟩ := inverse_dominates hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ a b 2
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ m ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact ((peakTest hR).integrable (μ:=μ) hR hz hy).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    filter_upwards [paths] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (peak_nn hR.le (hy ω).cont) (finite_peak hω R).2 2
  filter_upwards [paths,hh] with ω hω hi
  exact (peak_limit (hy ω).cont hω hi).pow 2

#print axioms height_limit
end DivisorProfile
