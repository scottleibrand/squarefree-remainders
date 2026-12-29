import Rigidity.SpectralLabels
import Rigidity.LowerOrderExtend
import Rigidity.BottomPrices

/-! Canonical path labels from an arbitrary set of split rows.
A path appends exactly the bit seen by the direct parent. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {i j v u : Slot k}

theorem spectral_common_prefix {u v w : List Bool}
    (hu : u <+: w) (hv : v <+: w) (hl : u.length ≤ v.length) : u <+: v := by
  rw [List.prefix_iff_eq_take] at hu hv ⊢
  conv_rhs => rw [hv,List.take_take,min_eq_left hl]
  exact hu

theorem spectral_prefix_snoc {u v : List Bool} {b : Bool} (h : u <+: v ++ [b]) :
    u = v ++ [b] ∨ u <+: v := by
  rcases le_or_gt u.length v.length with e|e
  · exact Or.inr (spectral_common_prefix h (List.prefix_append _ _) e)
  exact Or.inl (h.eq_of_length_le (by simpa using e))

def spectralTrace (L : SplitRows k) (j : Slot k) : List Bool :=
  if h : 0 < j.val then
    let i := (lowerOrder_parent h L).choose
    spectralTrace L i ++ [L.bit (L.left j) i]
  else []
termination_by j.val
decreasing_by exact (lowerOrder_parent h L).choose_spec.1.1

theorem spectralTrace_step (h : directSplit L i j) :
    spectralTrace L j = spectralTrace L i ++ [L.bit (L.left j) i] := by
  have hj : 0 < j.val := Nat.zero_le i.val |>.trans_lt h.1.1
  rw [spectralTrace,dite_eq_left hj,(lowerOrder_parent hj L).choose_spec.unique h]

theorem spectralTrace_root (L : SplitRows k) (hi : i.val = 0) :
    spectralTrace L i = [] := by
  rw [spectralTrace,dite_eq_right (by omega)]

theorem spectralTrace_bit {i j : Slot k} (h : splitAncestor L i j) :
    spectralTrace L i ++ [L.bit (L.left j) i] <+: spectralTrace L j := by
  obtain ⟨v,hv⟩ := lowerOrder_parent (Nat.zero_le i.val |>.trans_lt h.1 : 0 < j.val) L
  rw [spectralTrace_step hv]
  rcases lowerOrder_predecessor hv h with rfl|e
  · exact List.prefix_refl _
  rw [←hv.1.2 i e.1]
  exact (spectralTrace_bit e).trans (List.prefix_append _ _)
termination_by j.val
decreasing_by exact hv.1.1

theorem spectralTrace_inj (hc : canonicalRows L) (i j : Slot k)
    (h : spectralTrace L i = spectralTrace L j) : i = j := by
  rcases Nat.eq_zero_or_pos i.val with hi|hi
  · rw [spectralTrace_root L hi] at h
    rcases Nat.eq_zero_or_pos j.val with hj|hj
    · exact Fin.ext (hi.trans hj.symm)
    obtain ⟨v,hv⟩ := lowerOrder_parent hj L
    rw [spectralTrace_step hv] at h
    simp at h
  obtain ⟨u,hu⟩ := lowerOrder_parent hi L
  rw [spectralTrace_step hu] at h
  rcases Nat.eq_zero_or_pos j.val with hj|hj
  · rw [spectralTrace_root L hj] at h
    simp at h
  obtain ⟨v,hv⟩ := lowerOrder_parent hj L
  rw [spectralTrace_step hv] at h
  have hl := congrArg List.length h
  simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at hl
  obtain ⟨h₁,h₂⟩ := List.append_inj h hl
  have e := spectralTrace_inj hc u v h₁
  subst v
  by_contra he
  exact hu.2 ⟨j,hv.1,hv.same_side hc hu.1 (by simpa using h₂) he⟩
termination_by i.val
decreasing_by exact hu.1.1


theorem spectralTrace_closed (L : SplitRows k) (j : Slot k) (u : List Bool)
    (h : u <+: spectralTrace L j) :
    ∃ i, spectralTrace L i = u ∧ (i = j ∨ splitAncestor L i j) := by
  rcases Nat.eq_zero_or_pos j.val with hj|hj
  · rw [spectralTrace_root L hj] at h
    have hu : u = [] := by simpa using h
    exact ⟨j,(spectralTrace_root L hj).trans hu.symm,Or.inl rfl⟩
  obtain ⟨v,hv⟩ := lowerOrder_parent hj L
  rw [spectralTrace_step hv] at h
  rcases spectral_prefix_snoc h with he|he
  · exact ⟨j,(spectralTrace_step hv).trans he.symm,Or.inl rfl⟩
  obtain ⟨i,hi,e⟩ := spectralTrace_closed L v u he
  refine ⟨i,hi,Or.inr ?_⟩
  rcases e with rfl|e
  · exact hv.1
  exact (e.trans_child hv.1).1
termination_by j.val
decreasing_by exact hv.1.1

theorem canonicalRows.spectralLabels (hc : canonicalRows L) :
    ∃ W, SpectralLabels L W := by
  let W := spectralTrace L
  have hinj : Function.Injective W := fun i j => spectralTrace_inj hc i j
  have hanc (i j) : splitAncestor L i j ↔ W i <+: W j ∧ i ≠ j := by
    constructor
    · intro h
      exact ⟨(List.prefix_append _ _).trans (spectralTrace_bit h),h.1.ne⟩
    rintro ⟨h,hne⟩
    obtain ⟨v,hv,hd⟩ := spectralTrace_closed L j _ h
    have e : v = i := hinj hv
    subst v
    exact hd.resolve_left hne
  refine ⟨W,hc,hinj,fun i u hu => ?_,hanc,?_⟩
  · obtain ⟨j,hj,_⟩ := spectralTrace_closed L i u hu
    exact ⟨j,hj⟩
  intro i j
  constructor
  · intro e
    have g := spectralTrace_bit (hc.left_true e)
    rwa [e] at g
  intro h
  have e : splitAncestor L i j :=
    (hanc i j).mpr ⟨(List.prefix_append _ _).trans h,fun e => by
      subst i;have g := h.length_le;simp at g⟩
  have p : W i ++ [L.bit (L.left j) i] <+: W j := spectralTrace_bit e
  have q := spectral_common_prefix p h (by simp)
  have r := q.eq_of_length (by simp)
  simpa using r

end
end Rigidity
