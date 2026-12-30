import Compact
import Square
open Real MeasureTheory Set Filter Topology StickFour
noncomputable section
namespace PeakUpper

def remainder := (Ioi cutoff ×ˢ (univ : Set ℝ)).indicator wedge

theorem remainder_bound : Integrable remainder plane ∧ (∫ p, remainder p ∂plane) ≤ 9/100 := by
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
  have ms : MeasurableSet (Ioi cutoff ×ˢ (univ : Set ℝ)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  refine ⟨hi.indicator ms,?_⟩
  rw [remainder,integral_indicator ms,setIntegral_prod _ (hi.integrableOn)]
  simp only [Measure.restrict_univ,wedge_int]
  refine le_trans (setIntegral_mono_on ht tail_price.1 measurableSet_Ioi ?_) tail_price.2
  exact fun _ h => inner_bound (lt_trans (by unfold cutoff; positivity) (mem_Ioi.mp h))
def Controls (s : Pt → Prop) (k : ℝ) := ∃ f : Pt → ℝ, Integrable f plane ∧
    (∫ p, f p ∂plane) ≤ k ∧ (∀ p, 0 ≤ f p) ∧ ∀ p, s p → actual p ≤ f p

lemma Controls.twice {s r : Pt → Prop} {k : ℝ} (h : Controls s k) (g : Pt → Pt)
    (hg : MeasurePreserving g plane plane) (inv : Function.Involutive g)
    (he : ∀ p, actual (g p) = actual p) (hr : ∀ p, r p → s p ∨ s (g p)) :
    Controls r (2*k) := by
  obtain ⟨f,hf,hk,hn,hb⟩ := h
  have hi := hg.integrable_comp_of_integrable hf
  have emb : MeasurableEmbedding g :=
    (MeasurableEquiv.ofInvolutive g inv hg.measurable).measurableEmbedding
  refine ⟨fun p => f p + f (g p),hf.add hi,?_,fun p => add_nonneg (hn _) (hn _),?_⟩
  · have e := integral_add hf hi
    simp only [Function.comp_def,hg.integral_comp emb] at e
    rw [e]
    linarith
  intro p hp
  rcases hr p hp with a|b
  · exact le_add_of_le_of_nonneg (hb _ a) (hn _)
  · exact le_add_of_nonneg_of_le (hn _) ((he p).symm.le.trans (hb _ b))

theorem mass_reduction (f : Pt → ℝ) (hi : Integrable f plane)
    (hn : ∀ p, 0 ≤ f p) (hb : (∫ p, f p ∂plane) ≤ 10.155731)
    (hl : ∀ p ∈ box, actual (shear p) ≤ f p) :
    Integrable (fun ω => mass ω ^ 2) sticks ∧
    (∫ ω, mass ω ^ 2 ∂sticks)*π^2 ≤ 12*(10.155731+9/100) := by
  let k : ℝ := 10.155731+9/100
  have hw : Controls (fun p => 0 ≤ p.2 ∧ p.2 ≤ p.1) k := by
    have hf := shear_preserves.symm.integrable_comp_of_integrable hi
    obtain ⟨hr,ht⟩ := remainder_bound
    have hp (p : Pt) : 0 ≤ remainder p := indicator_nonneg (fun _ _ => wedge_nn _) _
    refine ⟨_,hf.add hr,?_,fun p => add_nonneg (hn _) (hp _),?_⟩
    · simp only [Pi.add_apply]
      rw [integral_add hf hr]
      have changeVar := shear_preserves.symm.integral_comp shear.symm.measurableEmbedding f
      simp only [Function.comp_def] at *
      rw [changeVar]
      exact add_le_add hb ht
    intro p h
    change actual p ≤ f (shear.symm p) + remainder p
    by_cases a : p.1 ≤ cutoff
    · apply le_add_of_le_of_nonneg _ (hp _)
      have hx : shear.symm p ∈ box := by
        change p.2 ∈ Icc (0:ℝ) cutoff ∧ p.1-p.2 ∈ Icc (0:ℝ) cutoff
        exact ⟨⟨h.1,h.2.trans a⟩,sub_nonneg.mpr h.2,by linarith [h.1]⟩
      simpa using hl _ hx
    apply le_add_of_nonneg_of_le (hn _)
    rw [remainder,indicator_of_mem (show p ∈ Ioi cutoff ×ˢ (univ : Set ℝ) from
      ⟨lt_of_not_ge a,mem_univ _⟩),wedge,indicator_of_mem (show p.2 ∈ Icc 0 p.1 from h)]
    exact envelope p.1 p.2
  have hq : Controls (fun p => 0 ≤ p.1 ∧ 0 ≤ p.2) (2*k) := by
    apply hw.twice Prod.swap Measure.measurePreserving_swap (fun _ => rfl)
      (fun p => swap_actual p.1 p.2)
    exact fun p hp => (le_total p.2 p.1).imp (fun l => ⟨hp.2,l⟩) (fun l => ⟨hp.1,l⟩)
  have hh : Controls (fun p => 0 ≤ p.1) (2*(2*k)) := by
    apply hq.twice (Prod.map id Neg.neg)
      ((MeasurePreserving.id _).prod (Measure.measurePreserving_neg _))
      (by intro p; simp [Prod.map]) (fun p => flip_actual p.1 p.2)
    exact fun p hp => (le_total 0 p.2).imp (fun l => ⟨hp,l⟩) (fun l => ⟨hp,neg_nonneg.mpr l⟩)
  have hall : Controls (fun _ => True) (2*(2*(2*k))) := by
    apply hh.twice (Prod.map Neg.neg id)
      ((Measure.measurePreserving_neg _).prod (MeasurePreserving.id _))
      (by intro p; simp [Prod.map])
    · intro p
      exact (swap_actual p.2 (-p.1)).trans ((flip_actual _ _).trans (swap_actual _ _))
    exact fun p _ => (le_total 0 p.1).imp id (fun l => neg_nonneg.mpr l)
  obtain ⟨g,hg,hk,_,hd⟩ := hall
  obtain ⟨int,bound⟩ := mass_bound (fun p => hd p trivial) hg
  refine ⟨int,?_⟩
  unfold k at hk
  linarith only [bound,hk]
#print axioms mass_reduction
end PeakUpper
