import Charts

/-! Appending a disjoint rooted piece can only improve the old
coefficients. The new coefficients are exactly those of the piece
with its own incoming edge. -/
namespace Ties
open Finset
noncomputable section
variable {p : Word → ℝ} {l s : List Word} {a : Word} {R T : Finset Word}

lemma old_rises (H : Growth p) (l : List Word) (e : a ∉ s) :
    (sweep p 0 0 l a).1 ≤ (sweep p 0 0 (l++s) a).1 := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s j ih =>
    rw [List.mem_append,not_or,List.mem_singleton] at e
    rw [←List.append_assoc,sweep_append p 0 0 (l++s),sweep_cons,sweep_nil]
    exact (ih e.1).trans (rise H (partial_safe H _) e.2)

lemma new_untouched (p : Word → ℝ) (e : ∀ j ∈ l, ¬a <+: j) (s : List Word) :
    sweep p 0 0 (l++s) a = sweep p 0 0 s a := by
  have u : branch a l = [] := List.eq_nil_iff_forall_not_mem.mpr
    (fun j m => (e j (branch_mem.mp m).1) (branch_mem.mp m).2)
  have v : branch a (l++s) = branch a s := by simp [branch] at u ⊢; simp_all
  rw [projected _ _ a _ a (List.prefix_refl _),v,
    ←projected _ _ a s a (List.prefix_refl _)]

theorem combine_cost (H : Growth p) (d : ∀ i ∈ T, ∀ j ∈ R, ¬i <+: j) :
    cost p R + cost p T ≤ cost p (R ∪ T) := by
  let Q := Priority.basic p
  let l := Q.order R
  let s := Q.order T
  have e : Disjoint R T := disjoint_left.mpr
    (fun i m h => d i h i m (List.prefix_refl _))
  have ld := (Q.sorted R).parents H
  have sd := (Q.sorted T).parents H
  have nd : ParentsFirst (l++s) := by
    refine ⟨List.nodup_append.mpr ⟨ld.1,sd.1,?_⟩,
      List.pairwise_append.mpr ⟨ld.2,sd.2,?_⟩⟩
    · intro i x j y h
      exact d j (Q.mem.mp y) i (Q.mem.mp x) (h ▸ List.prefix_refl _)
    exact fun i x j y f => d j (Q.mem.mp y) i (Q.mem.mp x) f.1
  have lu : l.toFinset = R := Q.as_set _
  have su : s.toFinset = T := Q.as_set _
  have u : (l++s).toFinset = R ∪ T := by rw [List.toFinset_append,lu,su]
  have z := cost_max H nd
  rw [u] at z
  apply le_trans _ z
  change (surplus p 0 l).1 + (surplus p 0 s).1 ≤ _
  rw [surplus,surplus,surplus,u,lu,su,sum_union e,Prod.fst_add]
  simp only [Prod.fst_sum,Prod.fst_add]
  apply add_le_add
  · apply sum_le_sum
    intro i m
    apply add_le_add_right
    exact old_rises H l (fun x => disjoint_left.mp e m (Q.mem.mp x))
  apply sum_le_sum
  intro j m
  rw [new_untouched p (l:=l) (fun i x => d j m i (Q.mem.mp x)) s]

#print axioms combine_cost
end
end Ties
