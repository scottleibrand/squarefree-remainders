import Events

/-! Realize the abstract Abel comparison on the common suffix of two
tests differing by the insertion of one bottom split w. -/
namespace Ties
open Real Finset
noncomputable section
variable {p : Word → ℝ} {w j r : Word} {C E : State} {l : List Word} {q : ℝ}

def Along (w : Word) (C E : State) := ∀ a, ¬ a <+: w → E a = C a

def change (w : Word) (C E : State) (k : ℕ) := (delta w w.length C E k).1

lemma Along.off (h : Along w C E) (e : ¬w <+: j) : OffPath w w.length j C E := by
  intro a f no
  exact h a (fun u => no (earlier_iff.mpr ⟨u,by rintro rfl; contradiction⟩))

lemma Along.add (p) (h : Along w C E) (e : ¬w <+: j) :
    Along w (addSplit p 0 C j) (addSplit p 0 E j) := by
  intro a no
  by_cases ha : a <+: j
  · exact (h.off e).add _ _ _ ha (fun x => no x.1)
  rw [away _ _ _ ha,away _ _ _ ha,h a no]

lemma Along.schedule (p) (h : Along w C E) (e : ¬w <+: j) (e' : ¬earlier j w) :
    Changes (p j) (change w C E) (change w (addSplit p 0 C j) (addSplit p 0 E j)) := by
  obtain ⟨M⟩ := meet_exists w w.length j
  intro k
  refine Or.inr ⟨max k M.d,(pathInput p 0 C j k).1,?_⟩
  unfold change
  rw [(h.off e).update p 0 M le_rfl e' k,evalPath,evalPath,(h.off e).change p 0 M k]
  simp only [Prod.fst_add,Prod.fst_sub,pushSoft,add_sub_assoc]

lemma Along.total (H : Growth p) (h : Along w C E) (e : ¬w <+: j)
    (e' : ¬earlier j w) (f : earlier r j) :
    change w (addSplit p 0 C j) (addSplit p 0 E j) r.length = change w C E r.length +
      ((emit H r E j).increment (E r).1 - (emit H r C j).increment (C r).1) := by
  obtain ⟨M⟩ := meet_exists w w.length j
  unfold change
  rw [(h.off e).update p 0 M le_rfl e' r.length,
    emit_increment H _ f,emit_increment H _ f,(h.off e).change p 0 M r.length]
  simp only [Prod.fst_add,Prod.fst_sub]
  ring

theorem later_events (H : Growth p) (h : Along w C E)
    (off : ∀ j ∈ l, ¬w <+: j ∧ ¬earlier j w)
    (below : ∀ j ∈ l, earlier r j)
    (sort : l.Pairwise (fun i j => p i ≤ p j))
    (top : ∀ j ∈ l, q ≤ p j) :
    Later r.length q (change w C E) (events H r C l) (C r).1 (events H r E l) (E r).1 := by
  induction l generalizing q C E with
  | nil => exact .stop _ _ _ _
  | cons j l ih =>
    obtain ⟨a,b⟩ := off _ List.mem_cons_self
    have f := below _ List.mem_cons_self
    rw [events,events]
    refine .step (E:=change w (addSplit p 0 C j) (addSplit p 0 E j))
      (emit H r C j) (emit H r E j) rfl (top _ List.mem_cons_self) (h.schedule p a b)
      (h.total H a b f) ?_
    rw [emit_next _ _ f,emit_next _ _ f]
    exact ih (h.add p a) (fun _ m => off _ (List.mem_cons_of_mem _ m))
      (fun _ m => below _ (List.mem_cons_of_mem _ m))
      (List.pairwise_cons.mp sort).2 (List.pairwise_cons.mp sort).1

#print axioms Along.total
#print axioms later_events
end
end Ties
