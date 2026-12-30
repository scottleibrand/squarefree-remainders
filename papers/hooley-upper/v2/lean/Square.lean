import Symmetry
import Mathlib.MeasureTheory.Group.Prod
open Real MeasureTheory Set Filter Topology
noncomputable section
namespace PeakUpper

def box := Icc (0:ℝ) cutoff ×ˢ Icc (0:ℝ) cutoff
def shear : Pt ≃ᵐ Pt where
  toFun p := (p.1+p.2,p.1)
  invFun p := (p.2,p.1-p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_fst
  measurable_invFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd)

lemma shear_preserves : MeasurePreserving shear plane plane :=
  Measure.measurePreserving_swap.comp (measurePreserving_prod_add volume volume)

def price (p : Pt) := cap (p.1+p.2,p.1)

lemma price_ct : Continuous price := cap_ct.comp (by fun_prop : Continuous (fun p : Pt => (p.1+p.2,p.1)))

lemma triangle : (∫ t in Iic cutoff, sectionMass t) ≤ (∫ p in box, price p ∂plane) := by
  let s := Iic cutoff ×ˢ (univ : Set ℝ)
  have ms : MeasurableSet s := measurableSet_Iic.prod MeasurableSet.univ
  have mb : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hi : IntegrableOn wedge s plane := by
    unfold IntegrableOn s plane
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    apply (integrable_prod_iff wedge_m.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall wedge_row,?_⟩
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (wedge_nn _),wedge_int]
    exact halfline
  have hj : IntegrableOn price box plane :=
    price_ct.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have e : (∫ p, indicator s wedge p ∂plane) = ∫ t in Iic cutoff, sectionMass t := by
    rw [integral_indicator ms,setIntegral_prod _ hi]
    simp only [Measure.restrict_univ,wedge_int]
  rw [← e,← shear_preserves.integral_comp shear.measurableEmbedding,← integral_indicator mb]
  apply integral_mono (shear_preserves.integrable_comp_of_integrable (hi.integrable_indicator ms))
    (hj.integrable_indicator mb)
  intro p
  change s.indicator wedge (shear p) ≤ box.indicator price p
  have hn : 0 ≤ box.indicator price p := indicator_nonneg (fun _ _ => cap_nn _) _
  by_cases h : shear p ∈ s
  · rw [indicator_of_mem h]
    change p.1+p.2 ≤ cutoff ∧ _ at h
    change (Icc 0 (p.1+p.2)).indicator (fun u => cap (p.1+p.2,u)) p.1 ≤ _
    by_cases a : p.1 ∈ Icc 0 (p.1+p.2)
    · have b : p ∈ box := by
        obtain ⟨ha,hb⟩ := a
        exact ⟨⟨ha,hb.trans h.1⟩,⟨by linarith,by linarith [h.1]⟩⟩
      rw [indicator_of_mem a,indicator_of_mem b]
      exact le_rfl
    rw [indicator_of_notMem a]
    exact hn
  rw [indicator_of_notMem h]
  exact hn

theorem square_reduction (h : (∫ p in box, price p ∂plane) ≤ compact) :
    ∃ c : ℝ, c < 2.71 ∧ ∀ w : ℝ, 0 < w → Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (⨆ a : ℝ, (↑(n.divisors.filter fun d : ℕ =>
          Real.log d ∈ Ioc a (a + w)).card : ℝ)) ^ 2) /
            (x * Real.log x)) atTop (𝓝 (w ^ 2 * c)) :=
  finite_reduction (triangle.trans h)

#print axioms square_reduction
end PeakUpper
