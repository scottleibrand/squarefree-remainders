import Schedules
import TreeCost

/-! Prepend a time interval to a decreasing timetable. Intervals of
duration zero and simultaneous erasures are allowed. -/
namespace Ties
open Finset MeasureTheory Filter
noncomputable section

def active (V : Finset Word) (A : Word → ℝ) (t : ℝ) :=
  V.filter (fun x => 0 < t ∧ t < A x)

variable {S V : Finset Word} {A : Word → ℝ} {t u : ℝ} {x : Word}

@[simp] lemma active_mem : x ∈ active V A t ↔ x ∈ V ∧ 0 < t ∧ t < A x := mem_filter

lemma active_sub (V A t) : active V A t ⊆ V := filter_subset _ _

lemma active_empty (V A) (e : t ≤ 0) : active V A t = ∅ := by
  ext; simp [e.not_gt]

lemma empty_tree : Ancestral ∅ := by intro a ha; simp at ha

structure Times (V : Finset Word) (A : Word → ℝ) : Prop where
  nn : ∀ x, 0 ≤ A x
  off : ∀ x, x ∉ V → A x = 0
  tree : ∀ t, Ancestral (active V A t)

lemma Times.until (h : Times V A) : Until (active V A) A := by
  intro u s e
  rw [active_mem]
  refine ⟨fun a => a.2.2,fun a => ⟨?_,e,a⟩⟩
  by_contra bad
  rw [h.off _ bad] at a
  exact e.not_ge a.le

def advance (V : Finset Word) (A : Word → ℝ) (u : ℝ) : Word → ℝ :=
  fun x => if x ∈ V then u+A x else 0

theorem active_first (V) (e : ∀ x, 0 ≤ A x) (s : 0 < t) (r : t < u) :
    active V (advance V A u) t = V := by
  ext x
  by_cases a : x ∈ V
  · simp [a,s,advance,show t < u+A x by linarith [e x]]
  · simp [a]

theorem active_rest (e : S ⊆ V) (a : Times S A) (g : 0 ≤ u) (s : u < t) :
    active V (advance V A u) t = active S A (t-u) := by
  ext x
  rw [active_mem,active_mem]
  constructor
  · rintro ⟨h,_,f⟩
    rw [advance,ite_eq_left h] at f
    by_cases j : x ∈ S
    · exact ⟨j,by linarith,by linarith⟩
    · linarith [a.off x j]
  · rintro ⟨h,d,b⟩
    refine ⟨e h,by linarith,?_⟩
    rw [advance,ite_eq_left (e h)]
    linarith

theorem Times.extend (e : S ⊆ V) (a : Times S A) (h : Ancestral V) (g : 0 ≤ u) :
    Times V (advance V A u) := by
  refine ⟨fun x => ?_,fun x hx => by simp [advance,hx],?_⟩
  · unfold advance
    split
    · exact add_nonneg g (a.nn _)
    · exact le_rfl
  intro t
  by_cases ht : 0 < t
  · rcases lt_or_ge t u with b|b
    · rw [active_first V a.nn ht b]
      exact h
    · rcases b.eq_or_lt with q|q
      · subst t
        intro b hb
        obtain ⟨hb,_,f⟩ := active_mem.mp hb
        rw [advance,ite_eq_left hb] at f
        have m : 0 < A b := by linarith
        have bs : b ∈ S := by by_contra ne; linarith [a.off b ne]
        have ab : b ∈ active S A (A b/2) := active_mem.mpr ⟨bs,by linarith,by linarith⟩
        refine ⟨List.nil_prefix,fun w hw wb => ?_⟩
        obtain ⟨ws,_,time⟩ := active_mem.mp ((a.tree _ b ab).2 w hw wb)
        refine active_mem.mpr ⟨e ws,ht,?_⟩
        rw [advance,ite_eq_left (e ws)]; linarith
      · rw [active_rest e a g q]; exact a.tree _
  rw [active_empty _ _ (not_lt.mp ht)]
  exact empty_tree

lemma ae_other (t : ℝ) : ∀ᵐ s : ℝ, s ≠ t := by
  rw [ae_iff]
  simp

#print axioms Times.extend
end
end Ties
