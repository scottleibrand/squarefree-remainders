import LoopTree

/-! If an anchored test goes past the bottom of the current block,
it contains the root of the next block on at least one path. -/
namespace Ties
open Finset
noncomputable section
variable {n : ℕ} {p : Word → ℝ} {w a b j : Word} {S : Finset Word}

lemma Rooted.remove_cut (h : Rooted w S) (t : earlier w b) (m : b ∈ S) :
    let R := S \ cut b S
    let T := cut b S
    R ⊂ S ∧ T ⊂ S ∧ S = R ∪ T ∧ Rooted w R ∧ Rooted b T ∧ R.Nonempty ∧
    (∀ i ∈ T, ∀ k ∈ R, ¬i <+: k) := by
  dsimp only
  have ub : cut b S ⊆ S := fun _ e => (mem_cut.mp e).1
  have v := h.here ⟨b,m⟩
  have o : w ∉ cut b S := fun y => t.2.not_ge (mem_cut.mp y).2.length_le
  have x : b ∈ cut b S := mem_cut.mpr ⟨m,List.prefix_refl _⟩
  refine ⟨⟨sdiff_subset,fun f => (mem_sdiff.mp (f m)).2 x⟩,⟨ub,fun f => o (f v)⟩,
    (sdiff_union_of_subset ub).symm,?_,h.desc t.1,⟨w,mem_sdiff.mpr ⟨v,o⟩⟩,?_⟩
  · intro i hi
    obtain ⟨y,z⟩ := mem_sdiff.mp hi
    refine ⟨(h _ y).1,fun k f g => mem_sdiff.mpr ⟨(h _ y).2 _ f g,?_⟩⟩
    exact fun u => z (mem_cut.mpr ⟨y,(mem_cut.mp u).2.trans g⟩)
  intro i hi k hk f
  obtain ⟨y,z⟩ := mem_sdiff.mp hk
  exact z (mem_cut.mpr ⟨y,(mem_cut.mp hi).2.trans f⟩)

namespace LoopTree
lemma restart (A : Ready p n) (x : Anchor p n a) (v : a <+: b)
    (y : b.length = a.length + n + 1) : Anchor p n b := by
  obtain ⟨j,rfl⟩ := v
  cases j using List.reverseRecOn with
  | nil => simp at y; omega
  | append_singleton j c =>
    simp only [List.length_append,List.length_singleton] at y
    have e : j.length = n := by omega
    have g : ¬ (addr p n (a++j)).val.length < n := by rw [(follows A x e.le).1,e]; omega
    rw [Anchor,←List.append_assoc,next,step,dite_eq_right g]
    rfl

lemma passes_seam (A : Ready p n) (x : Anchor p n a) (m : w ∈ hang a (nodes n))
    (s : Rooted w S) (z : ¬ S ⊆ hang a (nodes n)) :
    ∃ b ∈ S, earlier w b ∧ Anchor p n b := by
  rw [←hang_nodes] at m z
  obtain ⟨j,u,v⟩ := not_subset.mp z
  obtain ⟨e,t⟩ := mem_cut.mp m
  have k := (s j u).1
  have d : a.length+n+1 ≤ j.length := Nat.lt_of_not_ge
    (fun h => v (mem_cut.mpr ⟨nodes_mem.mpr h,t.trans k⟩))
  let b := j.take (a.length+n+1)
  have l : b.length = a.length+n+1 := List.length_take_of_le d
  have q : w <+: b := under_take k ((nodes_mem.mp e).trans (Nat.le_succ _))
  exact ⟨b,(s j u).2 _ q (List.take_prefix _ _),
    ⟨q,by rw [l]; exact Nat.lt_succ_of_le (nodes_mem.mp e)⟩,restart A x (t.trans q) l⟩

theorem repeated (A : Ready p n) (x : Anchor p n a) :
    Replica p (price p n) door a (nodes n) (price p n a) :=
  fun _ m => (follows A x (nodes_mem.mp m)).2

#print axioms Rooted.remove_cut
#print axioms LoopTree.passes_seam
end LoopTree
end
end Ties
