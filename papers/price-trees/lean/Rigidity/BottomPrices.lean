import Rigidity.BottomOrder
import Rigidity.PressureGame

/-! Lower bottom prices to their floors before invoking the original
program. The mass bound is applied to the lowered prices. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {v w : Slot k} {p r : Prices k}

theorem directSplit.unique {u : Slot k} (h : directSplit L u w)
    (h' : directSplit L v w) : u = v := by
  rcases lt_trichotomy u v with hl | he | hg
  · exact (h.2 ⟨v,⟨hl,fun i hi =>
      (h.1.2 i hi).trans (h'.1.2 i (lt_trans hi hl)).symm⟩,h'.1⟩).elim
  · exact he
  exact (h'.2 ⟨u,⟨hg,fun i hi =>
    (h'.1.2 i hi).trans (h.1.2 i (lt_trans hi hg)).symm⟩,h.1⟩).elim

theorem bottom_parent (hk : 3 ≤ k) (h : w ∈ bottomSet L) : ∃ v, directSplit L v w := by
  have ht : 0 < w.val := by
    by_contra! he
    have hg : splitAncestor L w ⟨1,by omega⟩ :=
      ⟨show w.val < 1 by omega, fun t hi => ((show t.val < w.val from hi).not_ge (by omega)).elim⟩
    exact ancestor_not_bottom hg h
  let s := univ.filter fun v => splitAncestor L v w
  have hs : s.Nonempty := by
    refine ⟨⟨0,by omega⟩,mem_filter.mpr ⟨mem_univ _,⟨?_,?_⟩⟩⟩
    · exact ht
    intro t h
    have : t.val < 0 := h
    omega
  obtain ⟨v,hv,hm⟩ := s.exists_max_image id hs
  refine ⟨v,(mem_filter.mp hv).2,?_⟩
  rintro ⟨u,hvu,huw⟩
  exact hvu.1.not_ge (hm u (mem_filter.mpr ⟨mem_univ _,huw⟩))

structure bottomPrices (L : SplitRows k) (p r : Prices k) : Prop where
  positive : ∀ v, 0 < r v
  le : ∀ v, r v ≤ p v
  fixed : ∀ v, v ∉ bottomSet L → r v = p v
  cone : ∀ v w, directSplit L v w → 7/5 * r v ≤ r w
  floor : ∀ v w, directSplit L v w → w ∈ bottomSet L → r w = 7/5 * r v

theorem bottomPrices_exists (hk : 3 ≤ k) (hp : p ∈ conePrices L) (hp' : ∀ v, 0 < p v) :
    ∃ r, bottomPrices L p r := by
  let r (v) := if h : v ∈ bottomSet L then (7/5) * p (bottom_parent hk h).choose else p v
  have hf (v) (h : v ∉ bottomSet L) : r v = p v := by simp [r,h]
  have hfl (v w) (h : directSplit L v w) (hw : w ∈ bottomSet L) :
      r w = 7/5 * r v := by
    rw [hf _ (ancestor_not_bottom h.1)]
    simp [r,hw, (bottom_parent hk hw).choose_spec.unique h]
  refine ⟨r,?_,?_,hf,?_,hfl⟩
  · intro v
    unfold r
    split
    · exact mul_pos (by norm_num) (hp' _)
    exact hp' _
  · intro v
    by_cases hv : v ∈ bottomSet L
    · obtain ⟨u,hu⟩ := bottom_parent hk hv
      rw [hfl _ _ hu hv,hf _ (ancestor_not_bottom hu.1)]
      exact hp.2 u v hu.1
    exact (hf _ hv).le
  intro v w h
  by_cases hw : w ∈ bottomSet L
  · exact (hfl v w h hw).symm.le
  rw [hf _ hw,hf _ (ancestor_not_bottom h.1)]
  exact hp.2 v w h.1

theorem bottomPrices.normalize (hk : 2 ≤ k) (hr : bottomPrices L p r) :
    ∃ q ∈ conePrices L, (∀ v, 0 < q v) ∧ ∃ t : ℝ, 0 < t ∧ ∀ v, r v = t * q v := by
  let t := ∑ v, r v
  have ht : 0 < t := sum_pos (fun v _ => hr.positive v) ⟨⟨0,by omega⟩,mem_univ _⟩
  let q (v) := r v * t⁻¹
  have hq (v) : 0 < q v := mul_pos (hr.positive _) (inv_pos.mpr ht)
  refine ⟨q,?_,hq,t,ht,fun v => by unfold q; rw [mul_left_comm, mul_inv_cancel₀ ht.ne',mul_one]⟩
  rw [← flowPrices_eq]
  refine ⟨⟨fun v => (hq v).le,?_⟩,?_⟩
  · unfold q
    rw [← sum_mul]
    exact mul_inv_cancel₀ ht.ne'
  intro v w h
  unfold q
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hr.cone _ _ h) (inv_nonneg.mpr ht.le)

theorem bottomPrices.mass (hr : bottomPrices L p r) (hp : p ∈ conePrices L) :
    1 ≤ 7/2 * (∑ v ∈ bottomSet L, r v) + ∑ v, (p v - r v) := by
  let S := univ \ bottomSet L
  have hs (v) (hv : v ∈ S) : ∃ w, directSplit L v w := by
    by_contra h
    exact (mem_sdiff.mp hv).2 (mem_bottomSet.mpr fun w _ he => h ⟨w,he⟩)
  let f (v) := if h : v ∈ S then (hs v h).choose else v
  have hf (v) (hv : v ∈ S) : directSplit L v (f v) := by
    unfold f
    rw [dite_eq_left hv]
    exact (hs v hv).choose_spec
  have hi : Set.InjOn f S := by
    intro x hx y hy h
    have hh := hf x hx
    rw [h] at hh
    exact hh.unique (hf y hy)
  have he : 7/5 * ∑ v ∈ S, r v ≤ ∑ v, r v := by
    rw [mul_sum]
    calc
      _ ≤ ∑ v ∈ S, r (f v) := sum_le_sum fun v hv => hr.cone _ _ (hf v hv)
      _ = ∑ w ∈ S.image f, r w := (sum_image hi).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => (hr.positive v).le)
  have hsum : (∑ v ∈ S, r v) + ∑ v ∈ bottomSet L, r v = ∑ v, r v :=
    sum_sdiff (subset_univ _)
  rw [sum_sub_distrib,hp.1.2]
  linarith

end
end Rigidity
