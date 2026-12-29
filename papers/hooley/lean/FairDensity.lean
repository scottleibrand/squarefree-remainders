import FairLaw
import TentLaw

/-! The inverse transform is the continuous density of the fair subset sum.
Its maximum is attained on [0,1] and equals the height used in the limit. -/
open Filter Topology Set MeasureTheory
noncomputable section
namespace DeltaLimit.Fair
variable {p : ℕ → ℝ}

theorem bit_meas (h : HasSum p 1) : Measurable (bits p) := by
  have m (J : ℕ) : Measurable (fun u => ∏ j ∈ Finset.range J, bit u (p j)) := by
    refine Finset.measurable_prod _ (fun j _ => ?_)
    exact (show Continuous (fun u => bit u (p j)) by unfold bit phase wave; fun_prop).measurable
  apply measurable_of_tendsto_metrizable m
  apply tendsto_pi_nhds.mpr
  intro u
  exact bits_limit h u

lemma density (hp : HasSum p 1) (hi : Integrable (bits p)) :
    Continuous (invert (bits p)) ∧ (∀ y, 0 ≤ invert (bits p) y) ∧
    law p = volume.withDensity (fun y => ENNReal.ofReal (invert (bits p) y)) := by
  have := law_prob hp
  exact Tent.density (μ := law p) (spectrum hp) (bit_meas hp) hi

lemma area (hp : HasSum p 1) (hi : Integrable (bits p)) :
    (∫ y, invert (bits p) y) = 1 := by
  obtain ⟨hc,hn,hl⟩ := density hp hi
  have := law_prob hp
  have h : (∫ _y, (1 : ℝ) ∂law p) = 1 := by simp
  rw [hl,integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,mul_one] using h

lemma supported (hp : HasSum p 1) (hn : ∀ j, 0 ≤ p j) (hi : Integrable (bits p)) :
    ∀ y ∉ Icc (0:ℝ) 1, invert (bits p) y = 0 := by
  obtain ⟨hc,hpos,hl⟩ := density hp hi
  have ha : ∀ᵐ y ∂law p, y ∈ Icc (0:ℝ) 1 :=
    (ae_map_iff (selected_meas hp).aemeasurable measurableSet_Icc).mpr
      (Eventually.of_forall (selected_mem hp hn))
  rw [hl,ae_withDensity_iff hc.measurable.ennreal_ofReal] at ha
  have he : (invert (bits p)) =ᵐ[volume.restrict (Icc (0:ℝ) 1)ᶜ] (fun _ => 0) := by
    apply (ae_restrict_iff' measurableSet_Icc.compl).mpr
    filter_upwards [ha] with y hy hny
    exact le_antisymm (le_of_not_gt fun h => hny (hy (ENNReal.ofReal_ne_zero_iff.mpr h)))
      (hpos y)
  intro y hy
  exact Measure.eqOn_open_of_ae_eq he isClosed_Icc.isOpen_compl hc.continuousOn
    continuousOn_const (show y ∈ (Icc (0:ℝ) 1)ᶜ from hy)

theorem peak (hp : HasSum p 1) (hn : ∀ j, 0 ≤ p j) (hi : Integrable (bits p)) :
    IsGreatest (range (invert (bits p))) (height p) ∧
    ∃ y ∈ Icc (0:ℝ) 1, invert (bits p) y = height p := by
  have h := height_spec hp
  have ⟨hc,hpos,_⟩ := density hp hi
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr
    (show (0:ℝ) ≤ 1 from zero_le_one)) hc.continuousOn
  have hmax : ∀ t, invert (bits p) t ≤ invert (bits p) y := by
    intro t
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · exact hm ht
    rw [supported hp hn hi t ht]
    exact hpos y
  have he : invert (bits p) y = height p := by
    refine le_antisymm (h.1 (mem_insert_of_mem _ (mem_range_self y))) (h.2 ?_)
    rintro _ (rfl | ⟨t,rfl⟩)
    · exact hpos y
    · exact hmax t
  refine ⟨⟨⟨y,he⟩,?_⟩,y,hy,he⟩
  rintro _ ⟨t,rfl⟩
  exact (hmax t).trans_eq he

/-- All assertions for a fixed nonnegative mass partition, before averaging
over random partitions. Only the L¹ condition on its spectrum is required. -/
theorem subset_density (hp : HasSum p 1) (hn : ∀ j, 0 ≤ p j)
    (hi : Integrable (fun u => ‖bits p u‖)) :
    let f := invert (bits p)
    Continuous f ∧ (∀ y, 0 ≤ f y) ∧ (∀ y ∉ Icc (0:ℝ) 1, f y = 0) ∧
    (∫ y, f y) = 1 ∧ law p = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
    IsGreatest (range f) (height p) ∧ ∃ y ∈ Icc (0:ℝ) 1, f y = height p := by
  have h := (integrable_norm_iff (bit_meas hp).aestronglyMeasurable).mp hi
  have ⟨hc,hpos,hl⟩ := density hp h
  exact ⟨hc,hpos,supported hp hn h,area hp h,hl,peak hp hn h⟩

#print axioms subset_density
end DeltaLimit.Fair
