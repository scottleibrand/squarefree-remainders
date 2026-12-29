import Rigidity.SharpMoveEdges

/-! The new ancestry relation agrees on retained slots. Each moved
slot has its old grandparent as its new parent and has no descendant. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {w v u i j : Slot k}

theorem sharpRows_canonical (hc : canonicalRows L) : canonicalRows (sharpRows L hc) := by
  intro i x hx j hj
  change sharpBits L x i = true at hx
  change sharpBits L x j = sharpBits L (sharpLanding L i) j
  rw [sharpBits_landing hc]
  by_cases h : ∃ w, sharpMark L x w
  · obtain ⟨w,h⟩ := h
    rw [sharpBits_mark hc h] at hx ⊢
    by_cases hi : i = w
    · subst i
      rw [ite_eq_right hj.ne]
    rw [ite_eq_right hi] at hx
    have h' := sharpLanding_before hc hx
    rw [ite_eq_right (hj.trans h'.1).ne,sharpLanding_keep h'.2]
    exact hc _ _ hx _ hj
  rw [sharpBits_other h] at hx ⊢
  have hi : ¬ ∃ v u, sharpMove L i v u := by
    rintro ⟨v,u,g⟩
    exact h ⟨i,⟨v,u,g⟩,sharpMove_only hc g.1 hx⟩
  rw [sharpLanding_keep hi]
  exact hc _ _ hx _ hj

theorem sharpVacant_conflict (h : sharpSole L u v) (hi : u < i)
    (g : ∀ t, t ≤ u → L.bit (sharpVacant L u v) t = L.bit (L.left i) t) : False := by
  have hs : splitAncestor L u i :=
    ⟨hi,fun t ht => (sharpVacant_off _ _ _ ht.ne).symm.trans (g t ht.le)⟩
  exact sharpVacant_fresh _ _ _ ((g _ le_rfl).trans (h.side hs))

theorem sharpRows_path (hc : canonicalRows L) :
    splitAncestor (sharpRows L hc) i j ↔
      i < j ∧ ∀ t, t < i → L.bit (sharpLanding L i) t = L.bit (sharpLanding L j) t := by
  change (i < j ∧ ∀ t, t < i →
    sharpBits L (sharpLanding L i) t = sharpBits L (sharpLanding L j) t) ↔ _
  rw [sharpBits_landing hc,sharpBits_landing hc]

theorem sharpRows_retained {hc : canonicalRows L} (h : splitAncestor (sharpRows L hc) i j) :
    ¬ ∃ v u, sharpMove L i v u := by
  rintro ⟨v,u,hm⟩
  obtain ⟨hij,hp⟩ := (sharpRows_path hc).mp h
  have hui := hm.2.2.1.1.1.trans hm.2.1.1.1.1
  simp only [sharpLanding_move hm] at hp
  by_cases h' : ∃ v u, sharpMove L j v u
  · obtain ⟨y,x,h'⟩ := h'
    simp only [sharpLanding_move h'] at hp
    rcases lt_trichotomy u x with hl|rfl|hl
    · refine sharpVacant_conflict hm.2.2 hl fun t ht => ?_
      exact (hp t (ht.trans_lt hui)).trans (sharpVacant_off _ _ _ (ht.trans_lt hl).ne)
    · have e := hm.2.2.2 _ h'.2.2.1
      subst y
      exact hij.ne' (hm.2.1.2 _ h'.2.1.1)
    refine sharpVacant_conflict h'.2.2 hl fun t ht => ?_
    exact (hp t ((ht.trans_lt hl).trans hui)).symm.trans
      (sharpVacant_off _ _ _ (ht.trans_lt hl).ne)
  simp only [sharpLanding_keep h'] at hp
  exact sharpVacant_conflict hm.2.2 (hui.trans hij) fun t ht => hp t (ht.trans_lt hui)

theorem sharpRows_keep (hc : canonicalRows L) (h : ¬ ∃ v u, sharpMove L w v u) :
    splitAncestor (sharpRows L hc) i w ↔ splitAncestor L i w := by
  constructor
  · intro e
    have g := (sharpRows_path hc).mp e
    rw [sharpLanding_keep (sharpRows_retained e),sharpLanding_keep h] at g
    exact g
  intro e
  rw [sharpRows_path,sharpLanding_keep (sharpMove_kept e),sharpLanding_keep h]
  exact e

theorem sharpRows_move (hc : canonicalRows L) (h : sharpMove L w v u) :
    splitAncestor (sharpRows L hc) i w ↔ i = u ∨ splitAncestor L i u := by
  constructor
  · intro e
    have g := (sharpRows_path hc).mp e
    rw [sharpLanding_keep (sharpRows_retained e),sharpLanding_move h] at g
    rcases lt_trichotomy i u with hl|rfl|hl
    · exact Or.inr ⟨hl,fun t ht => (g.2 t ht).trans (sharpVacant_off _ _ _ (ht.trans hl).ne)⟩
    · exact Or.inl rfl
    exact (sharpVacant_conflict h.2.2 hl fun t ht => (g.2 t (ht.trans_lt hl)).symm).elim
  have hd := (h.2.2.1.1.trans_child h.2.1.1.1).1
  rw [sharpRows_path,sharpLanding_move h]
  rintro (rfl|e)
  · rw [sharpLanding_keep (sharpMove_kept hd)]
    exact ⟨hd.1,fun t ht => (sharpVacant_off _ _ _ ht.ne).symm⟩
  rw [sharpLanding_keep (sharpMove_kept e)]
  exact ⟨e.1.trans hd.1,fun t ht =>
    (e.2 t ht).trans (sharpVacant_off _ _ _ (ht.trans e.1).ne).symm⟩

theorem sharpRows_parent (hc : canonicalRows L) (h : sharpMove L w v u) :
    directSplit (sharpRows L hc) u w := by
  refine ⟨(sharpRows_move hc h).mpr (Or.inl rfl),?_⟩
  rintro ⟨i,hi,hj⟩
  rcases (sharpRows_move hc h).mp hj with rfl|e
  · exact lt_irrefl _ hi.1
  exact hi.1.not_ge e.1.le

end
end Rigidity
