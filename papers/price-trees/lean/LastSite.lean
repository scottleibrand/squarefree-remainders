import SetPrices

/-! A nested family of finite rooted sets can be built one site at a
time. The order may start at an arbitrary word. -/
namespace Ties
open Finset
noncomputable section
variable {r w : Word} {V S : Finset Word} {C : Set (Finset Word)}

def Nested (C : Set (Finset Word)) :=
  ∀ S ∈ C, ∀ R ∈ C, S ⊆ R ∨ R ⊆ S

lemma Rooted.erase (h : Rooted r V) (b : Bottom V w) : Rooted r (V.erase w) := by
  intro i hi
  obtain ⟨ne,m⟩ := mem_erase.mp hi
  refine ⟨(h i m).1,fun a g f => mem_erase.mpr ⟨?_,(h i m).2 a g f⟩⟩
  rintro rfl
  exact ne (b _ m f).symm

lemma Rooted.single (r) : Rooted r {r} := by
  intro i hi
  obtain rfl := mem_singleton.mp hi
  exact ⟨List.prefix_refl _,fun a x y => mem_singleton.mpr (y.eq_of_length
    (le_antisymm y.length_le x.length_le))⟩

lemma previous_test (h : Rooted r V) (v : V.Nonempty) (g : V ≠ {r})
    (ok : ∀ S ∈ C, S ⊆ V ∧ Rooted r S) (n : Nested C) :
    ∃ T, T ⊂ V ∧ r ∈ T ∧ Rooted r T ∧ ∀ S ∈ C, S ≠ V → S ⊆ T := by
  classical
  let F := V.powerset.filter (fun T => (T ∈ C ∨ T = {r}) ∧ T ≠ V ∧ T.Nonempty)
  have e : {r} ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (h.here v)),
    Or.inr rfl,Ne.symm g,singleton_nonempty r⟩
  obtain ⟨T,ht,max⟩ := F.exists_max_image card ⟨{r},e⟩
  obtain ⟨a,b,d,z⟩ := mem_filter.mp ht
  have u := mem_powerset.mp a
  have y : Rooted r T := b.elim (fun m => (ok _ m).2) (fun m => m.symm ▸ Rooted.single _)
  refine ⟨T,⟨u,fun q => d (Subset.antisymm u q)⟩,y.here z,y,?_⟩
  intro S hs ns
  rcases S.eq_empty_or_nonempty with rfl|ne
  · exact empty_subset _
  have f := max S (mem_filter.mpr ⟨mem_powerset.mpr (ok _ hs).1,Or.inl hs,ns,ne⟩)
  have c : S ⊆ T ∨ T ⊆ S := by
    rcases b with b|rfl
    · exact n S hs T b
    exact Or.inr (singleton_subset_iff.mpr ((ok _ hs).2.here ne))
  exact c.elim id (fun k => (eq_of_subset_of_card_le k f).symm.subset)

theorem last_site (h : Rooted r V) (v : V.Nonempty) (g : V ≠ {r})
    (ok : ∀ S ∈ C, S ⊆ V ∧ Rooted r S) (n : Nested C) :
    ∃ i b, i++[b] ∈ V ∧ i++[b] ≠ r ∧ Bottom V (i++[b]) ∧ i ∈ V.erase (i++[b]) ∧
      ∀ S ∈ C, S ≠ V → S ⊆ V.erase (i++[b]) := by
  obtain ⟨T,t,root,y,c⟩ := previous_test h v g ok n
  obtain ⟨w,m,a⟩ := has_bottom (sdiff_nonempty.mpr t.2)
  obtain ⟨e,u⟩ := mem_sdiff.mp m
  have ne : w ≠ r := fun z => u (z.symm ▸ root)
  have b : Bottom V w := by
    intro j hj f
    exact a j (mem_sdiff.mpr ⟨hj,fun l => u ((y _ l).2 w (h _ e).1 f)⟩) f
  cases w using List.reverseRecOn with
  | nil => exact (ne (List.prefix_nil.mp (h _ e).1).symm).elim
  | append_singleton i d =>
    refine ⟨i,d,e,ne,b,mem_erase.mpr ⟨(earlier_iff.mp (child_before i d)).2,?_⟩,?_⟩
    · exact (h _ e).2 i (previous (h _ e).1 (Ne.symm ne)) (List.prefix_append _ _)
    intro S hs f j hj
    have z := c S hs f hj
    exact mem_erase.mpr ⟨fun q => u (q ▸ z),t.1 z⟩

#print axioms last_site
end
end Ties
