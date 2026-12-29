import AddressBook

/-! Shifting the source price tree is the same as erasing the
incoming edge and dividing all prices by the local root price. -/
namespace Ties.Link
open Real Finset
noncomputable section
variable {p : Word → ℝ} {q : Word → Word → ℝ} {r : Word} {S : Finset Word}

lemma erase_empty (p : Word → ℝ) : mask [] p = p := by
  ext
  exact mask_on _ List.nil_prefix

lemma root_value (H : Growth p) (G : ∀ w, Growth (q w))
    (link : ∀ w i, p (w++i) = p w*q w i) (r : Word) (t : Ancestral S) :
    cost (mask r p) (hang r S) = p r * cost (q r) S := by
  let Q := Priority.basic p
  let l := Q.order (hang r S)
  have hl : l.toFinset = hang r S := Q.as_set _
  have sub (i) (m : i ∈ l) : r <+: i := (hang_tree.mpr t i (Q.mem.mp m)).1
  rw [island_value H (Q.sorted _) sub hl]
  obtain ⟨u,e⟩ := unplace sub
  have z : hang r u.toFinset = hang r S := by rw [←place_set,←e,hl]
  have f : u.toFinset = S := Subset.antisymm (hang_subset.mp z.le) (hang_subset.mp z.ge)
  have a : Replica (q r) p [] r u.toFinset (p r) := fun i _ => by
    rw [List.nil_append,link]
  have g : Sorted p (place r u) := e ▸ Q.sorted _
  have y := a.sorted (H.pos r) g
  rw [place_empty] at y
  change (surplus _ 0 l).1 = _
  rw [e,a.isolated (G _) H (H.pos r) (by rwa [f]),erase_empty,place_empty,
    sorted_value (G _) y f]

theorem local_equiv (H : Growth p) (G : ∀ w, Growth (q w))
    (link : ∀ w i, p (w++i) = p w*q w i) :
    LocalTests p ↔ ∀ w S, Ancestral S → S.Nonempty → log 3 - 1 ≤ cost (q w) S := by
  constructor
  · intro x w S t v
    let Q := Priority.basic p
    let T := hang w S
    have e : Rooted w T := hang_tree.mpr t
    have h := x w T e (hang_nonempty.mpr v) _ (Q.sorted T) (Q.as_set _)
    rw [mul_comm,←island_value H (Q.sorted T)
        (fun i y => (e i (Q.mem.mp y)).1) (Q.as_set T),root_value H G link _ t] at h
    exact le_of_mul_le_mul_left h (H.pos w)
  intro x w T k m l g e
  rw [←island_value H g (fun i y => (k i (e ▸ List.mem_toFinset.mpr y)).1) e]
  obtain ⟨S,rfl⟩ := unhang (fun i hi => (k _ hi).1)
  rw [mul_comm,root_value H G link _ (hang_tree.mp k)]
  exact mul_le_mul_of_nonneg_left (x w S (hang_tree.mp k) (hang_nonempty.mp m)) (H.pos w).le

lemma level_total (f : Word → ℝ) (n : ℕ) :
    (∑ w ∈ nodes n, f w) = ∑ k ∈ range (n+1), ∑ w ∈ level k, f w := by
  apply sum_biUnion
  intro i _ j _ ne
  exact disjoint_left.mpr (fun _ a b => ne ((level_mem.mp a).symm.trans (level_mem.mp b)))

#print axioms Ties.Link.local_equiv
#print axioms Ties.Link.level_total
end
end Ties.Link
