import Trunk

/-! Account for the entire initial trunk as a single scalar adjustment.
Additional subdivisions below its final vertex can only reduce it. -/
namespace Ties
open Real Finset
noncomputable section
variable {p : Word → ℝ} {u l : List Word} {r : Word}

lemma trunk_part (p) (b : ∀ i ∈ u, earlier i r) (v : ∀ j ∈ l, earlier r j) :
    ∑ i ∈ u.toFinset, sweep p 0 0 (u++r::l) i =
      part (sweep p 0 0 (u++r::l)) r 0 r.length := by
  rw [part_sum le_rfl]
  apply sum_subset
  · intro i hi
    exact (mem_section le_rfl).mpr ⟨b i (List.mem_toFinset.mp hi),Nat.zero_le _⟩
  intro i hi m
  have t := ((mem_section le_rfl).mp hi).1
  apply absent_zero p 0 rfl
  rw [List.mem_append,List.mem_cons,not_or,not_or]
  exact ⟨fun z => m (List.mem_toFinset.mpr z),(earlier_iff.mp t).2,
    fun z => t.2.asymm (v i z).2⟩

lemma trunk_ledger (H : Growth p) (g : ParentsFirst u) (b : ∀ i ∈ u, earlier i r)
    (v : ∀ j ∈ l, earlier r j) :
    (surplus p 0 (u++r::l)).1 = (surplus (mask r p) 0 (r::l)).1 +
      (∑ i ∈ u.toFinset, freeTerm p 0 i).1 - bonus p r +
      trunkCharge r (sweep p 0 0 (u++r::l)) (sweep (mask r p) 0 0 (r::l)) := by
  have d : Disjoint u.toFinset (r::l).toFinset := by
    apply disjoint_left.mpr
    intro i hi m
    have e := b i (List.mem_toFinset.mp hi)
    rcases List.mem_cons.mp (List.mem_toFinset.mp m) with eq|f
    · exact (earlier_iff.mp e).2 eq
    exact e.2.asymm (v i f).2
  have out : r ∉ l.toFinset := fun m =>
    lt_irrefl _ (v r (List.mem_toFinset.mp m)).2
  let C := sweep p 0 0 (u++r::l)
  let E := sweep (mask r p) 0 0 (r::l)
  have e := (trunk_loss H g b v).1
  have fe : (∑ a ∈ l.toFinset, (freeTerm p 0 a + C a)).1 =
      (∑ a ∈ l.toFinset, (freeTerm (mask r p) 0 a + E a)).1 := by
    rw [Prod.fst_sum,Prod.fst_sum]
    apply sum_congr rfl
    intro i hi
    have z := v i (List.mem_toFinset.mp hi)
    have ze : (E i).1 = (C i).1 := e _ z
    simp only [freeTerm,Prod.fst_add,Prod.fst_sub,children,leaf,masked_bonus p z,
      mask_on p z.1,ze]
  have t : (freeTerm p 0 r).1 = (freeTerm (mask r p) 0 r).1 - bonus p r := by
    have y : bonus (mask r p) r = 0 := by
      simpa [pathInput,leaf,part] using root_input H r [] 0
    simp only [freeTerm,Prod.fst_sub,children,leaf,mask_on p (List.prefix_refl r),y]
    ring
  rw [surplus,surplus,List.toFinset_append,sum_union d,sum_add_distrib (s:=u.toFinset),
    trunk_part p b v,List.toFinset_cons,sum_insert out,sum_insert out]
  unfold C E at fe
  simp only [Prod.fst_add,t,fe,trunkCharge,spineSum]
  ring

theorem trunk_compare (H : Growth p) (g : ParentsFirst u) (b : ∀ i ∈ u, earlier i r)
    (v : ∀ j ∈ l, earlier r j) (a : (surplus p 0 (u++[r])).1 ≤ (surplus p 0 (u++r::l)).1) :
    (log 3 - 1)*p r ≤ (surplus (mask r p) 0 (r::l)).1 := by
  have one : (surplus (mask r p) 0 [r]).1 = (log 3 - 1)*p r := by
    have y : bonus (mask r p) r = 0 := by
      simpa [pathInput,leaf,part] using root_input H r [] 0
    have f : soft (p r) 0 = p r*log 3 := by norm_num [soft]
    simp only [surplus,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,sum_singleton,
      sweep_cons,sweep_nil,at_birth,freeTerm,leaf,children,Prod.fst_add,Prod.fst_sub,pushSoft,
      y,mask_on p (List.prefix_refl r),f]
    ring
  rw [trunk_ledger H g b (l:=[]) (by simp),trunk_ledger H g b v,one] at a
  linarith [(trunk_loss H g b v).2.2]

#print axioms trunk_compare
end
end Ties
