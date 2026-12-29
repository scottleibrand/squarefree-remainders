import LocalEquivalence
import Rigidity.ConvProgram

/-! Convert the chronological ancestry relation into word prefixes.
The linear charge is the logarithm of two times the parent's price. -/
namespace Ties.Link
open Finset Real Rigidity
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {W : Rigidity.Slot k → Word}
  {p : Word → ℝ} {i j v : Rigidity.Slot k} {U : Finset (Rigidity.Slot k)}

structure Labeling (L : SplitRows k) (W : Rigidity.Slot k → Word) extends Addresses W where
  before : ∀ i j, splitAncestor L i j ↔ earlier (W i) (W j)

lemma Labeling.immediate (h : Labeling L W) :
    directSplit L i v ↔ ∃ b, W v = W i++[b] := by
  constructor
  · intro m
    obtain ⟨⟨b,r⟩,lt⟩ := (h.before _ _).mp m.1
    cases b with
    | nil => simp at r; rw [r] at lt; exact (lt_irrefl _ lt).elim
    | cons e a =>
      have eq : W v = W i++[e]++a := by simpa using r.symm
      cases a with
      | nil => exact ⟨e,by simpa using eq⟩
      | cons z a =>
        have pre : W i++[e] <+: W v := ⟨_,eq.symm⟩
        obtain ⟨j,f⟩ := h.full _ _ pre
        exfalso
        apply m.2
        refine ⟨j,(h.before _ _).mpr ?_,(h.before _ _).mpr ?_⟩
        · rw [f]; exact child_before _ _
        rw [f]
        exact ⟨pre,by rw [eq];simp⟩
  rintro ⟨b,e⟩
  refine ⟨(h.before _ _).mpr (by rw [e]; exact child_before _ _),?_⟩
  rintro ⟨j,x,y⟩
  have a := ((h.before _ _).mp x).2
  have d := ((h.before _ _).mp y).2
  rw [e,List.length_append,List.length_singleton] at d
  omega

lemma Labeling.bonus (h : Labeling L W) (v : Rigidity.Slot k) (p : Word → ℝ) :
    (∑ i, if directSplit L i v then p (W i) * log 2 else 0) = Ties.bonus p (W v) := by
  classical
  cases e : W v using List.reverseRecOn with
  | nil =>
    have no (i) : ¬ directSplit L i v := by
      rw [h.immediate,e]
      simp
    simp [no,Ties.bonus]
  | append_singleton u b =>
    obtain ⟨i,y⟩ := h.full v u ⟨[b],e.symm⟩
    have e' : directSplit L i v := h.immediate.mpr ⟨b,by rw [y,e]⟩
    rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left e',y,bonus_child,mul_comm]
    intro j _ ne
    apply ite_eq_right
    intro m
    obtain ⟨c,r⟩ := h.immediate.mp m
    apply ne
    exact h.inj (by simpa [e,y] using congrArg List.dropLast r.symm)

lemma Labeling.closed_image (h : Labeling L W)
    (u : ∀ i j, splitAncestor L i j → j ∈ U → i ∈ U) : Ancestral (U.image W) := by
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  refine ⟨List.nil_prefix,?_⟩
  intro a _ ai
  rcases eq_or_ne a (W i) with rfl|ne
  · exact mem_image_of_mem W hi
  obtain ⟨j,e⟩ := h.full i a ai
  exact mem_image.mpr ⟨j,u j i ((h.before j i).mpr (by rw [e]; exact earlier_iff.mpr ⟨ai,ne⟩)) hi,e⟩

#print axioms Ties.Link.Labeling.bonus
#print axioms Ties.Link.Labeling.closed_image
end
end Ties.Link
