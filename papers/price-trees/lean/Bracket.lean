import Marginal

/-! Sign of the marginal surplus at the two admissible endpoints.
The old test need not be the entire tree. -/
namespace Ties
open Finset Real
noncomputable section
variable {p : Word → ℝ} {S : Finset Word} {w i : Word} {l : List Word} {b : Bool}

lemma child_before (i : Word) (b : Bool) : earlier i (i++[b]) :=
  ⟨List.prefix_append _ _,by simp⟩

theorem lower_ratio (H : Growth p) (m : i ∈ S)
    (u : ∀ j ∈ S, ¬(i++[b]) <+: j) (t : p (i++[b]) = 5/2*p i) :
    cost p (insert (i++[b]) S) ≤ cost p S := by
  let w := i++[b]
  have a := child_before i b
  have e : w ∉ S := fun g => u _ g (List.prefix_refl _)
  let Q := Priority.basic p
  obtain ⟨l,s,g,h⟩ := Q.erasing (mem_insert_self w S)
  rw [erase_insert e] at h
  have tall := Q.sorted (insert w S)
  rw [g] at tall
  have before : i ∈ l := by
    have z := Q.mem.mpr m
    rw [h,List.mem_append] at z
    exact z.resolve_right (fun c => tall.after H i c a)
  have nd : ParentsFirst l := ⟨(List.nodup_append.mp tall.1).1,
    (List.pairwise_append.mp (tall.parents H).2).1⟩
  change (surplus p 0 (Q.order (insert w S))).1 ≤ (surplus p 0 (Q.order S)).1
  rw [g,h]
  apply insertion_cap H
  · rw [←h,Q.mem]; exact e
  · intro j hj
    exact ⟨u j (Q.mem.mp (h.symm ▸ List.mem_append_right _ hj)),tall.after H _ hj⟩
  exact fun k => small_edge (H.pos i) t (input_lower H nd before b k)

lemma append_gain (H : Growth p) (e : w ∉ l) :
    (surplus p 0 l).1 + (gain (p w) (bonus p w) - p w) ≤ (surplus p 0 (l++[w])).1 := by
  let C := sweep p 0 0 l
  have eq : (l++[w]).toFinset = insert w l.toFinset := by ext; simp
  have rel : ∑ a ∈ l.toFinset, (freeTerm p 0 a+C a).1 ≤
      ∑ a ∈ l.toFinset, (freeTerm p 0 a+addSplit p 0 C w a).1 := by
    apply sum_le_sum
    intro a ha
    rw [Prod.fst_add,Prod.fst_add]
    exact add_le_add_right (rise H (partial_safe H l)
      (show a ≠ w from fun z => e (z ▸ List.mem_toFinset.mp ha))) _
  have v : (freeTerm p 0 w+addSplit p 0 C w w).1 = gain (p w) (bonus p w) - p w := by
    rw [at_birth]
    simp only [Prod.fst_add,Prod.fst_sub,freeTerm,children,leaf,pushSoft,gain]
    ring
  rw [surplus,surplus,eq,sum_insert (by simpa using e),sweep_append,sweep_cons,sweep_nil,
    Prod.fst_add,v,Prod.fst_sum,Prod.fst_sum,add_comm]
  exact add_le_add_right rel _

theorem upper_ratio (H : Growth p) (u : ∀ j ∈ S, ¬(i++[b]) <+: j)
    (t : p (i++[b]) = 5*p i) : cost p S ≤ cost p (insert (i++[b]) S) := by
  let w := i++[b]
  let Q := Priority.basic p
  let l := Q.order S
  have e : w ∉ l := fun g => u _ (Q.mem.mp g) (List.prefix_refl _)
  have d := (Q.sorted S).parents H
  have nd : ParentsFirst (l++[w]) := by
    refine ⟨List.nodup_append.mpr ⟨d.1,by simp,?_⟩,List.pairwise_append.mpr ⟨d.2,by simp,?_⟩⟩
    · intro a ha c hc eq
      exact e ((eq.trans (List.mem_singleton.mp hc)) ▸ ha)
    intro a ha c hc
    rw [List.mem_singleton.mp hc]
    exact fun g => u _ (Q.mem.mp ha) g.1
  have mx := cost_max H nd
  rw [show (l++[w]).toFinset = insert w S by ext; simp [l]] at mx
  have enough : 0 ≤ gain (p w) (bonus p w)-p w :=
    sub_nonneg.mpr (large_edge (H.pos i) t (bonus_child p i b).le)
  exact (le_add_of_nonneg_right enough).trans ((append_gain H e).trans mx)

#print axioms lower_ratio
#print axioms upper_ratio
end
end Ties
