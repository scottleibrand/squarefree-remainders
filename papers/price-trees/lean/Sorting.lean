import Propagation

/-! Among parent-first orders one sorted by price maximizes the
surplus. Ties can be resolved arbitrarily. -/
namespace Ties
open Finset
noncomputable section
variable {p : Word → ℝ} {l s u v : List Word} {j i : Word}

lemma sort_front (H : Growth p) (l : List Word)
    (e : ∀ a ∈ u, ¬i <+: a ∧ ¬a <+: i ∧ p i ≤ p a)
    (f : ∀ a ∈ v, ¬ earlier a i) :
    (surplus p 0 (l++(u++i::v))).1 ≤ (surplus p 0 (l++i::(u++v))).1 := by
  induction u generalizing l with
  | nil => exact le_rfl
  | cons j u ih =>
    obtain ⟨x,y,t⟩ := e j List.mem_cons_self
    have z := ih (l++[j]) (fun _ a => e _ (List.mem_cons_of_mem _ a))
    simp only [List.append_assoc,List.singleton_append] at z
    apply z.trans
    apply swap_sorted H x y t
    intro a h
    rcases List.mem_append.mp h with b|b
    · exact fun q => (e a (List.mem_cons_of_mem _ b)).2.1 q.1
    exact f a b

lemma sort_max_aux (H : Growth p) (a : Sorted p l) (b : ParentsFirst s)
    (mem : ∀ x, x ∈ l ↔ x ∈ s) (start : List Word) :
    (surplus p 0 (start++s)).1 ≤ (surplus p 0 (start++l)).1 := by
  induction l generalizing start s with
  | nil =>
    cases s with
    | nil => exact le_rfl
    | cons i s => exact (List.not_mem_nil ((mem i).mpr List.mem_cons_self)).elim
  | cons i l ih =>
    obtain ⟨u,v,rfl⟩ := List.append_of_mem ((mem i).mp List.mem_cons_self)
    have e (x : Word) : x ∈ l ↔ x ∈ u++v := by
      have m := mem x
      by_cases h : x = i
      · subst x
        have g : i ∉ u := fun k => (List.nodup_append.mp b.1).2.2 i k i List.mem_cons_self rfl
        have z : i ∉ v := (List.nodup_cons.mp b.1.of_append_right).1
        simp [g,z,(List.nodup_cons.mp a.1).1]
      · simpa [h] using m
    have small (x) (hx : x ∈ u) : ¬i <+: x ∧ ¬x <+: i ∧ p i ≤ p x := by
      have xl := (e x).mpr (List.mem_append_left _ hx)
      have ne : i ≠ x := fun eq => (List.nodup_cons.mp a.1).1 (eq ▸ xl)
      have le := (List.pairwise_cons.mp a.2).1 _ xl
      exact ⟨fun g => (List.pairwise_append.mp b.2).2.2 _ hx _ List.mem_cons_self
          (earlier_iff.mpr ⟨g,ne⟩),
        fun g => (H.strict (earlier_iff.mpr ⟨g,ne.symm⟩)).not_ge le,le⟩
    have rest : Sorted p l := ⟨a.1.of_cons,(List.pairwise_cons.mp a.2).2⟩
    have t : (u++v).Sublist (u++i::v) := (List.Sublist.refl v).cons i |>.append_left u
    have q := ih rest ⟨b.1.sublist t,b.2.sublist t⟩ e (start++[i])
    simp only [List.append_assoc,List.singleton_append] at q
    exact (sort_front H start small (List.pairwise_cons.mp
      (List.pairwise_append.mp b.2).2.1).1).trans q

theorem sort_max (H : Growth p) (a : Sorted p l) (b : ParentsFirst s)
    (mem : ∀ x, x ∈ l ↔ x ∈ s) : (surplus p 0 s).1 ≤ (surplus p 0 l).1 :=
  sort_max_aux H a b mem []

theorem cost_max (H : Growth p) (b : ParentsFirst s) :
    (surplus p 0 s).1 ≤ cost p s.toFinset :=
  sort_max H ((Priority.basic p).sorted _) b (fun _ => (Priority.mem _).trans List.mem_toFinset)

#print axioms sort_max
#print axioms cost_max
end
end Ties
