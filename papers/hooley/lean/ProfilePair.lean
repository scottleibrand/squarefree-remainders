import ProfileTransfer
import DeltaNormalized

/-! The limiting law inherits the arithmetic two-frequency bound with
one fixed constant on the entire plane. -/
noncomputable section
open Real Filter Topology MeasureTheory DeltaLimit
namespace DivisorProfile

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → Space} {Y : Ω → ℝ → ℂ}

theorem band_limit (hz : Measurable Z) (hm : ProfileLaw μ Z) (hf : Full)
    (hy : ∀ ω, Supported (Z ω) (Y ω)) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun x => average x fun n => bandHeight R x n ^ 2) atTop
      (𝓝 (∫ ω, peak R (Y ω) ^ 2 ∂μ)) := by
  simp_rw [band_eq]
  exact (peakTest hR).transfer hR hz hm hf hy

theorem pair_limit (hz : Measurable Z) (hm : ProfileLaw μ Z) (hf : Full)
    (hy : ∀ ω, Supported (Z ω) (Y ω)) (u v : ℝ) :
    Tendsto (fun x => average x fun n =>
      ‖phi n (log x)⁻¹ u‖ * ‖phi n (log x)⁻¹ v‖) atTop
      (𝓝 (∫ ω, ‖Y ω u‖ * ‖Y ω v‖ ∂μ)) := by
  let R := (1:ℝ) + |u| + |v|
  have hR : 0 < R := by unfold R; positivity
  have hu : |u| ≤ R := by unfold R; linarith [abs_nonneg v]
  have hv : |v| ≤ R := by unfold R; linarith [abs_nonneg u]
  exact (pairTest hu hv).transfer hR hz hm hf hy

theorem global_pair (hz : Measurable Z) (hm : ProfileLaw μ Z) (hf : Full)
    (hy : ∀ ω, Supported (Z ω) (Y ω)) (my : Measurable (fun z : Ω × ℝ => Y z.1 z.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ Band μ (fun p => C * kernel p) (fun z => ‖Y z.1 z.2‖) := by
  let x := fun i : ℕ => i+2
  have l : Tendsto x atTop atTop := tendsto_atTop_mono (f:=id) (fun i => by
    change i ≤ i+2
    omega) tendsto_id
  have pos (i : ℕ) : 0 < log (x i) :=
    log_pos (by exact_mod_cast (show 1 < x i by unfold x; omega))
  obtain ⟨C,hC,h⟩ := DeltaOrder.normalizedPair pos 1 zero_lt_one
  refine ⟨C,hC,my.norm,fun _ => norm_nonneg _,fun z => (hy z.1).bound z.2,?_⟩
  rintro ⟨u,v⟩
  have a : Tendsto (rescale x) atTop (𝓝 0) :=
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp l)).inv_tendsto_atTop
  have b (w : ℝ) : ∀ᶠ i in atTop, |w * rescale x i| ≤ 1 :=
    ((a.const_mul w).abs.eventually_le_const (by simp))
  refine le_of_tendsto ((pair_limit hz hm hf hy u v).comp l) ?_
  filter_upwards [b u,b v] with i hu hv
  exact h i u v hu hv

#print axioms band_limit
#print axioms pair_limit
#print axioms global_pair
end DivisorProfile
