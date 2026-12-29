import Priority

/-! The price sweep has a canonical vector of coefficient values.
Tied siblings may be reordered even though their velocities can change. -/
namespace Ties
open Finset
noncomputable section
variable {p f g : Word → ℝ} {C E F : State} {l s : List Word} {i j : Word}

lemma Same.trans (a : Same C E) (b : Same E F) : Same C F :=
  fun u => (b u).trans (a u)
lemma Same.symm (a : Same C E) : Same E C := fun u => (a u).symm

lemma Same.directions (p f g) (e : Same C E) (l : List Word) :
    Same (sweep p f C l) (sweep p g E l) := by
  induction l generalizing C E with
  | nil => exact e
  | cons j l ih =>
    apply ih
    intro a
    by_cases x : a = j
    · subst j; rw [at_birth,at_birth]; rfl
    by_cases ep : a <+: j
    · have u := earlier_iff.mpr ⟨ep,x⟩
      rw [at_ancestor _ _ _ u,at_ancestor _ _ _ u]
      simp only [Prod.fst_sub,evalPath,pushSoft,pathInput,Prod.fst_add,leaf,e.part]
    rw [away _ _ _ ep,away _ _ _ ep,e a]

theorem same_swap (H : Growth p) (f C) (ne : i ≠ j) (eq : p i = p j) :
    Same (duo p f C i j) (duo p f C j i) := by
  obtain ⟨M⟩ := meet_exists i i.length j
  exact duo_same p f C H M
    (fun e => (H.strict (earlier_iff.mpr ⟨e,ne⟩)).ne eq)
    (fun e => (H.strict (earlier_iff.mpr ⟨e,ne.symm⟩)).ne eq.symm) eq

lemma bring_first (H : Growth p) (f C) (s : List Word)
    (eq : ∀ j ∈ l, i ≠ j ∧ p i = p j) :
    Same (sweep p f C (l++i::s)) (sweep p f C (i::(l++s))) := by
  induction l generalizing C with
  | nil => exact fun _ => rfl
  | cons a l ih =>
    obtain ⟨ne,e⟩ := eq _ List.mem_cons_self
    exact (ih (addSplit p f C a) (fun j h => eq _ (List.mem_cons_of_mem _ h))).trans
      ((same_swap H f C ne.symm e.symm).run p f (l++s))

lemma sorted_delete (h : Sorted p (l++i::s)) : Sorted p (l++s) := by
  have t : (l++s).Sublist (l++i::s) := (List.Sublist.refl s).cons i |>.append_left l
  exact ⟨h.1.sublist t,h.2.sublist t⟩

theorem sorted_same (H : Growth p) (f C) (a : Sorted p l) (b : Sorted p s)
    (mem : ∀ x, x ∈ l ↔ x ∈ s) :
    Same (sweep p f C l) (sweep p f C s) := by
  induction l generalizing C s with
  | nil =>
    cases s with
    | nil => exact fun _ => rfl
    | cons j s => exact (List.not_mem_nil ((mem j).mpr List.mem_cons_self)).elim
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
    have tied (x) (hx : x ∈ u) : i ≠ x ∧ p i = p x := by
      have xl := (e x).mpr (List.mem_append_left _ hx)
      exact ⟨fun eq => (List.nodup_cons.mp a.1).1 (eq ▸ xl),
        le_antisymm ((List.pairwise_cons.mp a.2).1 _ xl)
          ((List.pairwise_append.mp b.2).2.2 _ hx _ List.mem_cons_self)⟩
    have rest : Sorted p l := ⟨a.1.of_cons,(List.pairwise_cons.mp a.2).2⟩
    exact (ih (addSplit p f C i) rest (sorted_delete b) e).trans
      (bring_first H f C v tied).symm

theorem interchangeable (H : Growth p) (f g) (a : Sorted p l) (b : Sorted p s)
    (mem : ∀ x, x ∈ l ↔ x ∈ s) :
    Same (sweep p f 0 l) (sweep p g 0 s) :=
  (sorted_same H f 0 a b mem).trans (Same.directions p f g (fun _ => rfl) s)

theorem price_independent (H : Growth p) (f g) (a : Sorted p l) (b : Sorted p s)
    (mem : ∀ x, x ∈ l ↔ x ∈ s) :
    (surplus p f l).1 = (surplus p g s).1 := by
  have he := interchangeable H f g a b mem
  have eq : l.toFinset = s.toFinset := by ext x; simpa using mem x
  rw [surplus,surplus,Prod.fst_sum,Prod.fst_sum,eq]
  apply sum_congr rfl
  intro x _
  rw [Prod.fst_add,Prod.fst_add,he x]
  rfl

#print axioms interchangeable
#print axioms price_independent
end
end Ties
