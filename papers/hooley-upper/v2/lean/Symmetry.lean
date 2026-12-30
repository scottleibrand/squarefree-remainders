import Wedge
open Real MeasureTheory Set Filter Topology
noncomputable section
namespace PeakUpper

lemma swap_cap (t u : ℝ) : cap (u,t) = cap (t,u) := by
  simp only [cap,penalty,harmonics,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,div_one,
    show (u-t)^2=(t-u)^2 by ring, show (2*u-2*t)^2=(2*t-2*u)^2 by ring,
    show (2*u-t)^2=(t-2*u)^2 by ring, show (u-2*t)^2=(2*t-u)^2 by ring]
  ring_nf

lemma flip_cap (t u : ℝ) : cap (t,-u) = cap (t,u) := by
  simp only [cap,penalty,harmonics,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,div_one,
    neg_sq,mul_neg,← sub_eq_add_neg,sub_neg_eq_add]
  ring_nf

abbrev Pt := ℝ × ℝ

def Covers (s : Pt → Prop) (k : ℝ) := ∃ f : Pt → ℝ, Integrable f plane ∧
    (∫ p, f p ∂plane) ≤ k ∧ (∀ p, 0 ≤ f p) ∧ ∀ p, s p → cap p ≤ f p

lemma Covers.twice {s r : Pt → Prop} {k : ℝ} (h : Covers s k) (g : Pt → Pt)
    (hg : MeasurePreserving g plane plane) (inv : Function.Involutive g)
    (he : ∀ p, cap (g p) = cap p) (hr : ∀ p, r p → s p ∨ s (g p)) :
    Covers r (2*k) := by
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

theorem finite_reduction (h : (∫ t in Iic cutoff, sectionMass t) ≤ compact) :
    ∃ c : ℝ, c < 2.71 ∧ ∀ w : ℝ, 0 < w → Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (⨆ a : ℝ, (↑(n.divisors.filter fun d : ℕ =>
          Real.log d ∈ Ioc a (a + w)).card : ℝ)) ^ 2) /
            (x * Real.log x)) atTop (𝓝 (w ^ 2 * c)) := by
  obtain ⟨hi,hb⟩ := wedge_bound h
  let k := compact+9/100
  have hw : Covers (fun p => 0 ≤ p.2 ∧ p.2 ≤ p.1) k :=
    ⟨wedge,hi,hb,wedge_nn,fun p hp => (indicator_of_mem
      (show p.2 ∈ Icc 0 p.1 from hp) (fun u => cap (p.1,u))).symm.le⟩
  have hq : Covers (fun p => 0 ≤ p.1 ∧ 0 ≤ p.2) (2*k) := by
    apply hw.twice Prod.swap Measure.measurePreserving_swap (fun _ => rfl)
      (fun p => swap_cap p.1 p.2)
    exact fun p hp => (le_total p.2 p.1).imp (fun l => ⟨hp.2,l⟩) (fun l => ⟨hp.1,l⟩)
  have hh : Covers (fun p => 0 ≤ p.1) (2*(2*k)) := by
    apply hq.twice (Prod.map id Neg.neg)
      ((MeasurePreserving.id _).prod (Measure.measurePreserving_neg _))
      (by intro p; simp [Prod.map]) (fun p => flip_cap p.1 p.2)
    exact fun p hp => (le_total 0 p.2).imp (fun l => ⟨hp,l⟩) (fun l => ⟨hp,neg_nonneg.mpr l⟩)
  have hall : Covers (fun _ => True) (2*(2*(2*k))) := by
    apply hh.twice (Prod.map Neg.neg id)
      ((Measure.measurePreserving_neg _).prod (MeasurePreserving.id _))
      (by intro p; simp [Prod.map])
    · intro p
      exact (swap_cap p.2 (-p.1)).trans ((flip_cap _ _).trans (swap_cap _ _))
    exact fun p _ => (le_total 0 p.1).imp id (fun l => neg_nonneg.mpr l)
  obtain ⟨f,hf,hk,_,hl⟩ := hall
  have hc : Integrable cap plane := by
    refine hf.mono' cap_ct.aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (cap_nn _)]
    exact hl _ trivial
  apply upper hc
  exact (integral_mono hc hf (fun p => hl p trivial)).trans (hk.trans (by unfold k; linarith))

#print axioms finite_reduction
end PeakUpper
