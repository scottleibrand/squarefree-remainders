import Tail
open Real MeasureTheory Set
noncomputable section
namespace PeakUpper

def wedge (p : ℝ × ℝ) := indicator (Icc 0 p.1) (fun u => cap (p.1,u)) p.2

lemma wedge_m : Measurable wedge := by
  have m : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} :=
    (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
  exact cap_ct.measurable.indicator m

lemma wedge_nn (p : ℝ × ℝ) : 0 ≤ wedge p := indicator_nonneg (fun _ _ => cap_nn _) _

lemma wedge_row (t : ℝ) : Integrable (fun u => wedge (t,u)) := by
  exact ((cap_ct.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
    (a:=0) (b:=t)).integrable_indicator measurableSet_Icc

lemma wedge_int (t : ℝ) : (∫ u, wedge (t,u)) = sectionMass t := by
  unfold wedge sectionMass
  dsimp only
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,integral_Ioc_eq_integral_Ioo]

lemma section_m : Measurable sectionMass := by
  simp_rw [show sectionMass = (fun t => ∫ u, wedge (t,u)) from funext fun t => (wedge_int t).symm]
  exact wedge_m.stronglyMeasurable.integral_prod_right'.measurable

lemma halfline : IntegrableOn sectionMass (Iic cutoff) := by
  have h : Integrable (indicator (Icc 0 cutoff) (fun _ => cutoff)) :=
    (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine h.integrableOn.mono' section_m.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (section_nn _)]
  by_cases k : 0 ≤ t
  · rw [indicator_of_mem (show t ∈ Icc 0 cutoff from ⟨k,ht⟩)]
    refine le_trans (integral_mono_of_nonneg (f:=fun u => cap (t,u))
      (g:=fun _ => (1:ℝ)) (μ:=volume.restrict (Ioo 0 t))
      (Filter.Eventually.of_forall fun _ => cap_nn _)
      (integrableOn_const measure_Ioo_lt_top.ne)
      (Filter.Eventually.of_forall fun _ => min_le_left _ _)) ?_
    simpa [Real.volume_real_Ioo,k] using (show t ≤ cutoff from ht)
  · simp [sectionMass,Ioo_eq_empty_of_le (le_of_not_ge k),indicator_of_notMem
      (show t ∉ Icc 0 cutoff from fun h => k h.1)]

theorem wedge_bound (h : (∫ t in Iic cutoff, sectionMass t) ≤ compact) :
    Integrable wedge plane ∧ (∫ p, wedge p ∂plane) ≤ compact+9/100 := by
  have ht : IntegrableOn sectionMass (Ioi cutoff) := by
    refine tail_price.1.mono' section_m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
    rw [Real.norm_eq_abs,abs_of_nonneg (section_nn _)]
    exact inner_bound (lt_trans (by unfold cutoff; positivity) (mem_Ioi.mp h))
  have hall : Integrable sectionMass := by
    have z := halfline.union ht
    rwa [Iic_union_Ioi,integrableOn_univ] at z
  have hi : Integrable wedge plane := by
    apply (integrable_prod_iff wedge_m.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall wedge_row,?_⟩
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (wedge_nn _),wedge_int]
    exact hall
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp_rw [wedge_int]
  rw [← integral_add_compl measurableSet_Iic hall,compl_Iic]
  refine add_le_add h (le_trans (setIntegral_mono_on ht tail_price.1 measurableSet_Ioi ?_) tail_price.2)
  exact fun _ h => inner_bound (lt_trans (by unfold cutoff; positivity) (mem_Ioi.mp h))

#print axioms wedge_bound
end PeakUpper
