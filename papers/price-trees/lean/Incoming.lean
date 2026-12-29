import AllPrices

/-! Omitting the incoming bonus can only increase surplus. The increase
is bounded above by the bonus and bounded below by the increase for
the singleton root test. -/
namespace Ties
open Finset Real
noncomputable section
variable {p : Word → ℝ} {r j : Word} {l : List Word} {S : Finset Word}

def incoming (p : Word → ℝ) (r : Word) (l : List Word) :=
  (sweep p 0 0 l r).1 - (sweep (mask r p) 0 0 l r).1

def opening (p : Word → ℝ) (r : Word) :=
  soft (p r) (bonus p r) - soft (p r) 0

lemma incoming_single (H : Growth p) (r) : incoming p r [r] = opening p r := by
  have e : bonus (mask r p) r = 0 := by
    simpa [pathInput,leaf,part] using root_input H r [] 0
  simp only [incoming,sweep_cons,sweep_nil,at_birth,Prod.fst_sub,pushSoft,leaf,children,
    mask_on p (List.prefix_refl r),e,opening]
  ring

lemma incoming_step (H : Growth p) (u : earlier r j) (a : 0 ≤ incoming p r l) :
    0 ≤ incoming p r (l++[j]) ∧ incoming p r (l++[j]) ≤ incoming p r l := by
  let C := sweep p 0 0 l
  let E := sweep (mask r p) 0 0 l
  let x := (pathInput p 0 C j (r.length+1)).1
  have eq : incoming p r (l++[j]) =
      soft (p j) (x+(C r).1) - soft (p j) (x+(E r).1) := by
    rw [incoming,sweep_append,sweep_append,sweep_cons,sweep_cons,sweep_nil,sweep_nil,
      at_ancestor _ _ _ u,at_ancestor _ _ _ u]
    simp only [evalPath,pushSoft,Prod.fst_sub,input_step _ _ _ u,Prod.fst_add,mask_on p u.1,
      (inside p 0 r l).input p 0 u (Nat.lt_succ_self _)]
    unfold x C E; ring
  have m : x+(E r).1 ≤ x+(C r).1 := add_le_add_right (sub_nonneg.mp a) _
  rw [eq]
  refine ⟨sub_nonneg.mpr ((soft_mono (H.pos _)).monotone m),?_⟩
  exact (soft_short (H.pos _) m).trans_eq (add_sub_add_left_eq_sub _ _ _)

lemma incoming_bounds (H : Growth p) (a : ∀ j ∈ l, earlier r j) :
    0 ≤ incoming p r (r::l) ∧ incoming p r (r::l) ≤ opening p r := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [incoming_single H]
    exact ⟨sub_nonneg.mpr ((soft_mono (H.pos _)).monotone (H.bonus_limits _).1),le_rfl⟩
  | append_singleton l j ih =>
    obtain ⟨x,y⟩ := ih (fun _ e => a _ (List.mem_append_left _ e))
    obtain ⟨u,v⟩ := incoming_step H (a j (by simp)) x
    exact ⟨u,v.trans y⟩

lemma root_first (a : Rooted r l.toFinset) (m : l.toFinset.Nonempty) (g : ParentsFirst l) :
    ∃ s, l = r::s ∧ ∀ j ∈ s, earlier r j := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem (List.mem_toFinset.mp (a.here m))
  have d : u = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i e
    have h := (a i (List.mem_toFinset.mpr (List.mem_append_left _ e))).1
    have ne : r ≠ i := fun z => (List.nodup_append.mp g.1).2.2 _ e _ List.mem_cons_self z.symm
    exact (List.pairwise_append.mp g.2).2.2 _ e _ List.mem_cons_self
      (earlier_iff.mpr ⟨h,ne⟩)
  subst u
  refine ⟨v,rfl,?_⟩
  intro j hj
  have b : r ≠ j := fun z => (List.nodup_cons.mp g.1).1 (z.symm ▸ hj)
  exact earlier_iff.mpr ⟨(a j (List.mem_toFinset.mpr (List.mem_cons_of_mem _ hj))).1,b⟩

lemma mask_difference (H : Growth p) (a : Rooted r l.toFinset) (m : l.toFinset.Nonempty) :
    (surplus (mask r p) 0 l).1 - (surplus p 0 l).1 =
      bonus p r - incoming p r l := by
  rw [surplus,surplus,Prod.fst_sum,Prod.fst_sum,←sum_sub_distrib,sum_eq_single_of_mem r (a.here m)]
  · have e : bonus (mask r p) r = 0 := by
      simpa [pathInput,leaf,part] using root_input H r [] 0
    simp only [Prod.fst_add,freeTerm,Prod.fst_sub,children,leaf,e,mask_on p (List.prefix_refl r),incoming]
    ring
  intro j hj ne
  have u := earlier_iff.mpr ⟨(a j hj).1,Ne.symm ne⟩
  simp only [Prod.fst_add,freeTerm,Prod.fst_sub,children,leaf,masked_bonus p u,
    mask_on p u.1,inside p 0 r l j u,sub_self]

#print axioms incoming_bounds
#print axioms mask_difference
end
end Ties
