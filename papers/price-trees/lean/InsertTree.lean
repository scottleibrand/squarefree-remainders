import InsertionTail

/-! The two-fifths contraction for an insertion anywhere in the ordered
list of descendants of a fixed root. -/
namespace Ties
open Real
noncomputable section
variable {p : Word → ℝ} {w j r : Word} {C : State} {l s : List Word}

theorem initial_change (p) (w : Word) (C : State) :
    change w C (addSplit p 0 C w) = fun k =>
      gain (p w) (bonus p w + (part C w k w.length).1) - gain (p w) (bonus p w) := by
  funext k
  unfold change delta gain
  rcases le_total k w.length with e|e
  · rw [part_path _ _ _ e le_rfl,evalPath,evalPath,input_band_end]
    simp only [pushSoft,pathInput,Prod.fst_sub,Prod.fst_add,leaf]
    ring
  · rw [part_nil _ _ e,part_nil _ _ e]
    simp

lemma event_extra (H : Growth p) (h : Safe p C) (e : earlier r w)
    (below : ∀ j ∈ s, earlier r j) (off : ∀ j ∈ s, ¬w <+: j)
    (sort : Sorted p (w::s)) :
    InsertAt (events H r C s) (events H r C (w::s)) (C r).1 := by
  rw [events]
  refine .extra (emit H r C w) (bonus p w) r.length
    (fun k => (part C w k w.length).1) (H.bonus_limits w).2
    (fun k => h.fst_hi _ _ _) (emit_input H C e) ?_
  have keep : Along w C (addSplit p 0 C w) := fun _ eq => away p 0 C eq
  obtain ⟨lt,sr⟩ := List.pairwise_cons.mp sort.2
  have side (j) (hj : j ∈ s) : ¬w <+: j ∧ ¬earlier j w :=
    ⟨off j hj,fun g => (H.strict g).not_ge (lt _ hj)⟩
  have a := later_events H keep side below sr lt
  rw [initial_change] at a
  rw [emit_next _ _ e]
  exact a

lemma before_extra (H : Growth p) (h : Safe p C) (e : earlier r w)
    (first : ∀ j ∈ l, earlier r j)
    (below : ∀ j ∈ s, earlier r j) (off : ∀ j ∈ s, ¬w <+: j)
    (sort : Sorted p (w::s)) :
    InsertAt (events H r C (l++s)) (events H r C (l++w::s)) (C r).1 := by
  induction l generalizing C with
  | nil => exact event_extra H h e below off sort
  | cons j l ih =>
    rw [List.cons_append,List.cons_append,events,events]
    apply InsertAt.before
    rw [emit_next _ _ (first _ List.mem_cons_self)]
    exact ih (h.add H (f:=0) (fun w => by simpa using (H.pos w).le) j)
      (fun _ g => first _ (List.mem_cons_of_mem _ g))

theorem insert_tree (H : Growth p) (e : earlier r w)
    (first : ∀ j ∈ l, earlier r j)
    (below : ∀ j ∈ s, earlier r j) (off : ∀ j ∈ s, ¬w <+: j)
    (sort : Sorted p (w::s)) (z) (hz : z ∈ Set.Icc (initial p r) 0) :
    InsertAt (events H r 0 (l++s)) (events H r 0 (l++w::s)) z := by
  have f : ∀ a ∈ l++s, earlier r a :=
    fun _ g => (List.mem_append.mp g).elim (first _) (below _)
  have g : ∀ a ∈ l++w::s, earlier r a := by
    intro a h
    rw [List.mem_append,List.mem_cons] at h
    rcases h with h|rfl|h
    · exact first _ h
    · exact e
    · exact below _ h
  rw [(match_seed r z).events_eq H f,(match_seed r z).events_eq H g]
  have a := before_extra H (seeded H hz) e first below off sort
  simpa only [show (seed r z r).1 = z from by simp [seed]] using a

#print axioms initial_change
#print axioms insert_tree
end
end Ties
