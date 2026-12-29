import Rigidity.BottomReserve
import Rigidity.BottomPrices
import Rigidity.BottomProjection
import Rigidity.ConvAtomBounds

/-! The reserve is uniform across all intermediate erasures and so
can be summed along the bottom slots in any order. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {i : Fin k} {A : SplitSet k}
  {q : BitColumn k → ℝ} {τ : Equiv.Perm (Slot k)} {p r : Prices k}

def bottomBranch (L : SplitRows k) (i : Fin k) (τ : Equiv.Perm (Slot k))
    (q : BitColumn k → ℝ) : Prop :=
  ∀ A, legalSplits L i A → ∀ v ∈ A, ∀ x, 0 < q x →
    branchLaw (childFree L A v false x) (childFree L A v true x) (retainedAtoms L τ q A v x)

private theorem erase_net (hk : 3 ≤ k) (hc : canonicalRows L) (hr : bottomPrices L p r)
    (hq : q ∈ probVectors (BitColumn k)) (hl : bottomBranch L i τ q)
    (ha : legalSplits L i A) (w : Slot k) (hw : w ∈ A) (hw' : w ∈ bottomSet L) :
    bottomNet L r τ q A + 54/1000 * r w ≤ bottomNet L r τ q (A.erase w) := by
  obtain ⟨v,hd⟩ := bottom_parent hk hw'
  have hv := ha.2 _ _ hd hw
  have hb : splitBottom L w A := fun j _ => mem_bottomSet.mp hw' j (mem_univ _)
  have he := hb.legal_erase ha
  have hv' := mem_erase.mpr ⟨hd.1.1.ne,hv⟩
  have h₁ := bottom_reserve ha hb hw hq (hl A ha w hw)
  have h₂ := erase_gain hc ha hb hd hw hq.1 (hl A ha v hv) (hl _ he v hv')
  have h₃ := mul_le_mul_of_nonneg_left h₁ (hr.positive v).le
  have h₄ := mul_le_mul_of_nonneg_left h₂ (hr.positive v).le
  unfold bottomNet
  rw [← add_sum_erase A _ hw,← add_sum_erase (A.erase w) _ hv',
    ← add_sum_erase (A.erase w) (fun j => r j * (retainedScore L τ q (A.erase w) j - 1)) hv']
  have h₅ :
      (∑ j ∈ (A.erase w).erase v, r j * (retainedScore L τ q A j - 1)) ≤
       ∑ j ∈ (A.erase w).erase v, r j * (retainedScore L τ q (A.erase w) j - 1) := by
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) (hr.positive j).le
    obtain ⟨hj',hj⟩ := mem_erase.mp (mem_of_mem_erase hj)
    exact score_erase_le hq.1 hj hj'
  rw [hr.floor _ _ hd hw']
  linarith only [h₃,h₄,h₅]

theorem erase_all_net (hk : 3 ≤ k) (hc : canonicalRows L) (hr : bottomPrices L p r)
    (hq : q ∈ probVectors (BitColumn k)) (hl : bottomBranch L i τ q) (ha : legalSplits L i A) :
    bottomNet L r τ q A + 54/1000 * (∑ w ∈ A ∩ bottomSet L, r w) ≤
      bottomNet L r τ q (A \ bottomSet L) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hn : (A ∩ bottomSet L).Nonempty
    · obtain ⟨w,hw'⟩ := hn
      obtain ⟨hw,hb⟩ := mem_inter.mp hw'
      have hs : splitBottom L w A := fun j _ => mem_bottomSet.mp hb j (mem_univ _)
      have h := ih (A.erase w) (erase_ssubset hw) (hs.legal_erase ha)
      have he : A.erase w ∩ bottomSet L = (A ∩ bottomSet L).erase w := by
        ext u; simp
      have hf : A.erase w \ bottomSet L = A \ bottomSet L := by
        ext u
        by_cases h : u = w <;> simp [h,hb]
      rw [he,hf] at h
      rw [← add_sum_erase _ r hw']
      linarith [erase_net hk hc hr hq hl ha w hw hb]
    have he : A \ bottomSet L = A := by
      ext w
      simp only [mem_sdiff,and_iff_left_iff_imp]
      exact fun hw hb => hn ⟨w,mem_inter.mpr ⟨hw,hb⟩⟩
    simp [he,not_nonempty_iff_eq_empty.mp hn]

theorem raise_all_net (hr : bottomPrices L p r) (hq : q ∈ probVectors (BitColumn k))
    (hl : bottomBranch L i τ q) (ha : legalSplits L i univ) :
    bottomNet L r τ q univ + 39/1000 * (∑ w, (p w - r w)) ≤ bottomNet L p τ q univ := by
  unfold bottomNet
  rw [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  by_cases hb : w ∈ bottomSet L
  · have h := (bottom_score ha (mem_bottomSet.mp hb) hw hq (hl _ ha w hw)).1
    have h' : 39/1000 ≤ retainedScore L τ q univ w - 1 := by linarith [log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr (hr.le w))]
  rw [hr.fixed w hb,sub_self,mul_zero,add_zero]

end
end Rigidity
