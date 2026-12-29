import Rigidity.BottomNet

/-! Single-stage inequalities for the reassigned chronology.
The last stage has two possible replacements. Their convex combination
uses the lowered mass and the difference of the two price vectors. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {e : Equiv.Perm (Slot k)}
  {p r s : Prices k} {i : Fin k}

theorem bottom_maximizer (hb : optimalBranches k) (hc : canonicalRows L)
    (hs : s ∈ conePrices L) (hs' : ∀ v, 0 < s v) {t : ℝ} (ht : ∀ v, r v = t * s v)
    (i : Fin k) : ∃ τ q, q ∈ probVectors (BitColumn k) ∧ bottomBranch L i τ q ∧
      bottomNet L r τ q (initialSplits i) = t * netPressure L i.val s := by
  obtain ⟨g,hg,hg'⟩ := splitPressure_max L i.val s
  obtain ⟨σ,q,hq,rfl⟩ := Set.mem_iUnion.mp hg
  obtain ⟨τ,hτ,hg⟩ := sorted_response (p := s) hq hg'.symm
  have hm : priceEval s (splitGradient L i.val τ q) = splitPressure L i.val s := by
    rw [hg]; exact hg'.symm
  refine ⟨τ,q,hq.1,hb L hc s hs hs' i τ hτ q hq hm,?_⟩
  rw [← bottomNet_init hm]
  simp only [bottomNet,ht,mul_assoc,mul_sum]

theorem initial_legal (L : SplitRows k) (i : Fin k) : legalSplits L i (initialSplits i) :=
  ⟨Subset.rfl,fun _ _ he hw =>
    mem_filter.mpr ⟨mem_univ _,lt_trans (show _ < _ from he.1.1) ((mem_filter.mp hw).2)⟩⟩

theorem strip_legal (L : SplitRows k) (i : Fin k) :
    legalSplits L i (initialSplits i \ bottomSet L) := by
  refine ⟨sdiff_subset,fun v w he hw => ?_⟩
  exact mem_sdiff.mpr ⟨(initial_legal L i).2 v w he (mem_sdiff.mp hw).1,
    ancestor_not_bottom he.1⟩

theorem bottomSorted.cone (he : bottomSorted L e) (hp : p ∈ conePrices (bottomRows L e)) :
    (p ∘ e) ∈ conePrices L :=
  ⟨⟨fun _ => hp.1.1 _,(Equiv.sum_comp e p).trans hp.1.2⟩,fun _ _ h => hp.2 _ _ (he.ancestor h)⟩

private theorem full_gain (hr : bottomPrices L p r) (hp : p ∈ conePrices L) {T x : ℝ}
    (h₁ : x + 54/1000 * (∑ v ∈ bottomSet L, r v) ≤ T)
    (h₂ : x + 39/1000 * (∑ v, (p v - r v)) ≤ T) :
    x + 1/99 ≤ T := by
  have hn := sum_nonneg (s := univ) fun v _ => sub_nonneg.mpr (hr.le v)
  linarith [hr.mass hp]

theorem bottom_stage (hk : 3 ≤ k) (hb : optimalBranches k) (hc : canonicalRows L)
    (he : bottomSorted L e) (hp : p ∈ conePrices (bottomRows L e))
    (hr : bottomPrices L (p ∘ e) r) (hs : s ∈ conePrices L) (hs' : ∀ v, 0 < s v)
    {t : ℝ} (ht : ∀ v, r v = t * s v) {T : ℝ}
    (hT : ∀ j : Fin k, netPressure (bottomRows L e) j.val p ≤ T) (i : Fin k) :
    t * netPressure L i.val s + (if i.val = k-1 then 1/99 else 0) ≤ T := by
  obtain ⟨τ,q,hq,hl,hmax⟩ := bottom_maximizer hb hc hs hs' ht i
  rw [← hmax]
  have h₁ : bottomNet L r τ q (initialSplits i) +
      54/1000 * (∑ v ∈ initialSplits i ∩ bottomSet L, r v) ≤ T := by
    obtain ⟨j,hj⟩ := he.prefix (by omega) i
    apply (erase_all_net hk hc hr hq hl (initial_legal L i)).trans
    apply le_trans _ ((bottomNet_project hc (strip_legal L i) hj hq p τ).trans (hT j))
    exact le_of_eq (sum_congr rfl fun v hv => by rw [hr.fixed v (mem_sdiff.mp hv).2])
  by_cases hi : i.val = k-1
  · have hu : initialSplits i = univ := by
      ext v
      simp [initialSplits,hi]
    rw [ite_eq_left hi,hu]
    rw [hu,univ_inter] at h₁
    apply full_gain hr (he.cone hp) h₁
    have ha := initial_legal L i
    rw [hu] at ha
    apply (raise_all_net hr hq hl ha).trans
    have hv (v) : (e v).val < i.val ↔ v ∈ (univ : SplitSet k) := by
      simp [hi,(e v).isLt]
    exact (bottomNet_project hc ha hv hq p τ).trans (hT i)
  rw [ite_eq_right hi]
  exact le_trans (add_le_add le_rfl (mul_nonneg (by norm_num) (sum_nonneg fun v _ =>
    (hr.positive v).le))) h₁

end
end Rigidity
