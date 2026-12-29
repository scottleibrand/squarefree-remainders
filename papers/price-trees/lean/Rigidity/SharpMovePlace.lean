import Rigidity.SharpMoveInputs

/-! The complement of the unique occupied child is represented by
one endpoint of the parent's edge. All descendants are on the other side. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {w v u i : Slot k}

theorem sharpSole.side (h : sharpSole L u v) (h' : splitAncestor L u i) :
    L.bit (L.left i) u = L.bit (L.left v) u := by
  let A := univ.filter fun x => splitAncestor L u x ∧ (x = i ∨ splitAncestor L x i)
  have hi : i ∈ A := mem_filter.mpr ⟨mem_univ _,h',Or.inl rfl⟩
  obtain ⟨x,hx,hm⟩ := A.exists_min_image id ⟨i,hi⟩
  obtain ⟨hu,he⟩ := (mem_filter.mp hx).2
  have hd : directSplit L u x := by
    refine ⟨hu,?_⟩
    rintro ⟨y,hy,hyx⟩
    have h₁ : splitAncestor L y i := by
      rcases he with rfl|g
      · exact hyx
      exact (hyx.trans_child g).1
    exact hyx.1.not_ge (hm y (mem_filter.mpr ⟨mem_univ _,hy,Or.inr h₁⟩))
  rw [←h.2 x hd]
  rcases he with rfl|g
  · rfl
  exact (hu.trans_child g).2

theorem sharpMove_left (hc : canonicalRows L) (h : directSplit L u v) :
    L.left v = L.left u ∨ L.left v = L.right u := by
  have e (i : Slot k) (hi : i ≠ u) : L.bit (L.left v) i = L.bit (L.left u) i := by
    rcases lt_or_gt_of_ne hi with hl|hl
    · exact (h.1.2 _ hl).symm
    rw [hc.later_false hl]
    by_contra! he
    have hv := hc.left_true (show L.bit (L.left v) i = true by simpa using he)
    exact h.2 ⟨i,⟨hl,fun j hj => (h.1.2 j hj).trans (hv.2 j (hj.trans hl)).symm⟩,hv⟩
  cases he : L.bit (L.left v) u with
  | false =>
    left
    apply L.distinct
    funext i
    by_cases hi : i = u
    · rw [hi,he,L.first]
    exact e i hi
  | true =>
    right
    apply L.distinct
    funext i
    by_cases hi : i = u
    · rw [hi,he,L.second]
    exact (e i hi).trans (L.off u i hi)

theorem sharpMove_only (hc : canonicalRows L) (hb : splitBottom L w univ)
    {y : Fin k} (hy : L.bit y w = true) : y = L.right w := by
  apply L.distinct
  funext i
  rcases lt_trichotomy i w with hl|rfl|hl
  · exact (hc w y hy i hl).trans (L.off w i hl.ne)
  · rw [hy,L.second]
  rw [← L.off _ _ hl.ne',hc.later_false hl]
  by_contra! he
  have hi : L.bit y i = true := by simpa using he
  have hd : splitAncestor L w i :=
    ⟨hl,fun j hj => (hc w y hy j hj).symm.trans (hc i y hi j (hj.trans hl))⟩
  exact ancestor_not_bottom hd (mem_bottomSet.mpr hb)

def sharpVacant (L : SplitRows k) (u v : Slot k) : Fin k :=
  if L.bit (L.left v) u then L.left u else L.right u

theorem sharpVacant_end (L : SplitRows k) (u v : Slot k) :
    sharpVacant L u v = L.left u ∨ sharpVacant L u v = L.right u := by
  unfold sharpVacant
  split <;> simp

theorem sharpVacant_off (L : SplitRows k) (u v : Slot k) (hi : i ≠ u) :
    L.bit (sharpVacant L u v) i = L.bit (L.left u) i := by
  rcases sharpVacant_end L u v with he|he
  · rw [he]
  rw [he,L.off _ _ hi]

theorem sharpVacant_fresh (L : SplitRows k) (u v : Slot k) :
    L.bit (sharpVacant L u v) u ≠ L.bit (L.left v) u := by
  unfold sharpVacant
  cases L.bit (L.left v) u <;> simp [L.first,L.second]

def sharpLanding (L : SplitRows k) (w : Slot k) :=
  if h : ∃ v u, sharpMove L w v u then sharpVacant L h.choose_spec.choose h.choose else L.left w

theorem sharpLanding_move (h : sharpMove L w v u) :
    sharpLanding L w = sharpVacant L u v := by
  have g : ∃ v u, sharpMove L w v u := ⟨v,u,h⟩
  have e := g.choose_spec.choose_spec.unique h
  rw [sharpLanding,dite_eq_left g,e.2,e.1]

theorem sharpLanding_keep (h : ¬ ∃ v u, sharpMove L w v u) :
    sharpLanding L w = L.left w := by
  rw [sharpLanding,dite_eq_right h]

theorem sharpLanding_before (hc : canonicalRows L)
    (h : L.bit (sharpLanding L w) i = true) : i < w ∧ ¬ ∃ v u, sharpMove L i v u := by
  suffices splitAncestor L i w from ⟨this.1,sharpMove_kept this⟩
  by_cases hm : ∃ v u, sharpMove L w v u
  · obtain ⟨v,u,hm⟩ := hm
    rw [sharpLanding_move hm] at h
    have hu := (hm.2.2.1.1.trans_child hm.2.1.1.1).1
    by_cases e : i = u
    · subst i; exact hu
    rw [sharpVacant_off _ _ _ e] at h
    exact ((hc.left_true h).trans_child hu).1
  rw [sharpLanding_keep hm] at h
  exact hc.left_true h

end
end Rigidity
