import CutPack
import TrunkLedger

/-! The calibrated prices pass the isolated test at *every* vertex.
The full system may have a charge at its own entrance. -/
namespace Ties
open Real Finset
noncomputable section
variable {r w : Word} {V S : Finset Word} {C : Set (Finset Word)}
  {p : Word → ℝ} {u l : List Word}

def AllTests (p : Word → ℝ) (V : Finset Word) :=
  ∀ w ∈ V, RootTests p w (cut w V)

lemma sorted_prefix (H : Growth p) (gu : Sorted p u) (gl : Sorted p l)
    (m : ∀ i ∈ u, ∀ j ∈ l, earlier i j) : Sorted p (u++l) := by
  refine ⟨List.nodup_append.mpr ⟨gu.1,gl.1,fun i a j b =>
    (earlier_iff.mp (m i a j b)).2⟩,List.pairwise_append.mpr ⟨gu.2,gl.2,?_⟩⟩
  exact fun i a j b => (H.strict (m i a j b)).le

lemma sorted_value (H : Growth p) (g : Sorted p l) (a : l.toFinset = S) :
    cost p S = (surplus p 0 l).1 := by
  subst S
  exact price_independent H 0 0 ((Priority.basic p).sorted _) g (by simp)

theorem Calibrated.branches (a : Calibrated p r V C) (h : Rooted r V) :
    AllTests p V := by
  intro w mw S sub t ne l g e
  have m := t.here ne
  let U := V.filter (fun i => earlier i w)
  have uSub : U ⊆ V := filter_subset _ _
  have sv : S ⊆ V := fun _ x => (mem_cut.mp (sub x)).1
  have ht : Rooted r (U ∪ S) := by
    intro i hi
    have mi := union_subset uSub sv hi
    refine ⟨(h i mi).1,?_⟩
    intro j rj ji
    have mj := (h i mi).2 j rj ji
    rcases mem_union.mp hi with x|x
    · have y := (mem_filter.mp x).2
      exact mem_union_left _ (mem_filter.mpr ⟨mj,ji.trans y.1,ji.length_le.trans_lt y.2⟩)
    have wi := (t i x).1
    rcases lt_or_ge j.length w.length with z|z
    · exact mem_union_left _ (mem_filter.mpr ⟨mj,depth_order ji wi z.le,z⟩)
    exact mem_union_right _ ((t i x).2 j (depth_order wi ji z) ji)
  have z := a.trunk _ (union_subset uSub sv) ht (U ∪ {w})
    (union_subset_union Subset.rfl (singleton_subset_iff.mpr m)) ⟨w,by simp⟩ (by
      intro i hi j hj no
      have x := (mem_union.mp hj).resolve_left (fun y => no (mem_union_left _ y))
      have v := (t j x).1
      rcases mem_union.mp hi with y|y
      · exact (mem_filter.mp y).2.1.trans v
      rw [mem_singleton.mp y]; exact v)
  let Q := Priority.basic p
  let u := Q.order U
  have b (i) (hi : i ∈ u) : earlier i w := (mem_filter.mp (Q.mem.mp hi)).2
  have gu : Sorted p u := Q.sorted _
  have first := sorted_prefix a.grows gu (l:=[w]) ⟨by simp,by simp⟩ (by simpa using b)
  have last := sorted_prefix a.grows gu g (by
    intro i hi j hj
    have y := (t j (e ▸ List.mem_toFinset.mpr hj)).1
    exact ⟨(b i hi).1.trans y,(b i hi).2.trans_le y.length_le⟩)
  have eu : u.toFinset = U := Q.as_set _
  rw [sorted_value a.grows first (by rw [List.toFinset_append,eu]; simp),
    sorted_value a.grows last (by rw [List.toFinset_append,eu,e])] at z
  subst S
  obtain ⟨k,rfl,v⟩ := root_first t ne (g.parents a.grows)
  exact trunk_compare a.grows (gu.parents a.grows) b v z

#print axioms Calibrated.branches
end
end Ties
