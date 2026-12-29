import Rigidity.SharpMovePlace

/-! Rewire the right representatives of all selected bottom edges
simultaneously. Each is still the unique row marked by its slot. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {w v u i : Slot k} {x y : Fin k}

def sharpMark (L : SplitRows k) (x : Fin k) (w : Slot k) :=
  (∃ v u, sharpMove L w v u) ∧ x = L.right w

def sharpBits (L : SplitRows k) (x : Fin k) (i : Slot k) : Bool :=
  if h : ∃ w, sharpMark L x w then
    if i = h.choose then true else L.bit (sharpLanding L h.choose) i
  else L.bit x i

theorem sharpMark_unique (hc : canonicalRows L) (h : sharpMark L x i) (g : sharpMark L x w) :
    i = w := by
  by_contra ne
  have ht : L.bit (L.right i) w = true := by rw [←h.2,g.2,L.second]
  rw [←L.off _ _ (Ne.symm ne)] at ht
  exact (sharpMove_kept (hc.left_true ht)) g.1

theorem sharpBits_mark (hc : canonicalRows L) (h : sharpMark L x w) (i : Slot k) :
    sharpBits L x i = if i = w then true else L.bit (sharpLanding L w) i := by
  have hm : ∃ w, sharpMark L x w := ⟨w,h⟩
  rw [sharpBits,dite_eq_left hm,sharpMark_unique hc hm.choose_spec h]

theorem sharpBits_other (h : ¬ ∃ w, sharpMark L x w) :
    sharpBits L x = L.bit x := by
  funext i
  rw [sharpBits,dite_eq_right h]

theorem sharpBits_landing (hc : canonicalRows L) (w : Slot k) :
    sharpBits L (sharpLanding L w) = L.bit (sharpLanding L w) := by
  apply sharpBits_other
  rintro ⟨i,hi⟩
  have h : L.bit (sharpLanding L w) i = true := by rw [hi.2,L.second]
  exact (sharpLanding_before hc h).2 hi.1

theorem sharpBits_endpoint (hc : canonicalRows L) (hw : ∃ v u, sharpMove L w v u)
    (h : sharpBits L x w = true) : x = L.right w := by
  by_cases he : ∃ i, sharpMark L x i
  · obtain ⟨i,hm⟩ := he
    rw [sharpBits_mark hc hm] at h
    split at h
    · rename_i e;rw [e,hm.2]
    exact ((sharpLanding_before hc h).2 hw).elim
  rw [sharpBits_other he] at h
  obtain ⟨v,u,hm⟩ := hw
  exact sharpMove_only hc hm.1 h

theorem sharpBits_distinct (hc : canonicalRows L) : Function.Injective (sharpBits L) := by
  intro x y e
  by_cases hx : ∃ w, sharpMark L x w
  · obtain ⟨w,h⟩ := hx
    refine h.2.trans (sharpBits_endpoint hc h.1 ?_).symm
    rw [←e,sharpBits_mark hc h,ite_eq_left rfl]
  by_cases hy : ∃ w, sharpMark L y w
  · obtain ⟨w,h⟩ := hy
    refine (sharpBits_endpoint hc h.1 ?_).trans h.2.symm
    rw [e,sharpBits_mark hc h,ite_eq_left rfl]
  rw [sharpBits_other hx,sharpBits_other hy] at e
  exact L.distinct e

theorem sharpBits_right (hc : canonicalRows L) (w : Slot k) (i : Slot k) :
    sharpBits L (L.right w) i = if i = w then true else L.bit (sharpLanding L w) i := by
  by_cases h : ∃ v u, sharpMove L w v u
  · exact sharpBits_mark hc (show sharpMark L (L.right w) w from ⟨h,rfl⟩) i
  have he : ¬ ∃ j, sharpMark L (L.right w) j := by
    rintro ⟨j,hj⟩
    have hn : j ≠ w := fun e => h (e ▸ hj.1)
    have g : L.bit (L.right w) j = true := by rw [hj.2,L.second]
    rw [← L.off _ _ hn] at g
    exact sharpMove_kept (hc.left_true g) hj.1
  rw [sharpBits_other he,sharpLanding_keep h]
  split
  · rename_i e; rw [e,L.second]
  exact (L.off _ _ (by assumption)).symm

theorem sharpBits_connected (hc : canonicalRows L) (f : Fin k → ℕ)
    (hf : ∀ i, f (sharpLanding L i) = f (L.right i)) : ∀ x y, f x = f y := by
  have ht (i j : Slot k) (hd : directSplit L i j) : f (L.left i) = f (L.right i) :=
    (congrArg f (sharpLanding_keep (sharpMove_kept hd.1))).symm.trans (hf i)
  apply L.connected f
  intro w
  rw [←hf w]
  by_cases hm : ∃ v u, sharpMove L w v u
  · obtain ⟨v,u,h⟩ := hm
    rw [sharpLanding_move h]
    have hv := h.2.1.1
    have hu := h.2.2.1
    have e (x : Fin k) (i j : Slot k) (d : directSplit L i j)
        (g : x = L.left i ∨ x = L.right i) : f x = f (L.left i) := by
      rcases g with rfl|rfl
      · rfl
      exact (ht i j d).symm
    exact (e _ _ _ hv (sharpMove_left hc hv)).trans ((e _ _ _ hu (sharpMove_left hc hu)).trans
      (e _ _ _ hu (sharpVacant_end L u v)).symm)
  rw [sharpLanding_keep hm]

def sharpRows (L : SplitRows k) (hc : canonicalRows L) : SplitRows k where
  left := sharpLanding L
  right := L.right
  bit := sharpBits L
  distinct := sharpBits_distinct hc
  first i := by
    rw [sharpBits_landing hc]
    apply Bool.eq_false_iff.mpr
    exact fun h => lt_irrefl _ (sharpLanding_before hc h).1
  second i := by rw [sharpBits_right hc,ite_eq_left rfl]
  off i j h := by rw [sharpBits_landing hc,sharpBits_right hc,ite_eq_right h]
  connected := sharpBits_connected hc

end
end Rigidity
