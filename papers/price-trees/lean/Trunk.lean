import Incoming

/-! All earlier decisions on the path to a local root behave as one
incoming bonus. Its contribution to the spine is nonnegative after
the root split and can only decrease at later decisions below it. -/
namespace Ties
open Real Finset
noncomputable section
variable {p : Word → ℝ} {u l : List Word} {r j : Word} {C E : State}

def trunkCharge (r : Word) (C E : State) := spineSum C r - (E r).1

lemma trunk_update (p C) (s : earlier r j) :
    spineSum (addSplit p 0 C j) r =
    soft (p j) ((pathInput p 0 C j (r.length+1)).1 + spineSum C r) -
      soft (p j) (pathInput p 0 C j (r.length+1)).1 := by
  have t : part (addSplit p 0 C j) r 0 r.length =
      part (addSplit p 0 C j) j 0 r.length :=
    sum_congr rfl fun _ e => congrArg _ (through s.1 (mem_Ico.mp e).2.le)
  rw [spineSum,t,part_path _ _ _ (Nat.zero_le _) s.2.le,at_ancestor _ _ _ s]
  simp only [evalPath,pushSoft,Prod.fst_sub,split_at p 0 C s (Nat.zero_le _),
    Prod.fst_add,spineSum]
  rw [show (pathInput p 0 C j (r.length+1)).1 + (C r).1 +
        (part C r 0 r.length).1 =
      (pathInput p 0 C j (r.length+1)).1 + ((part C r 0 r.length).1 + (C r).1) by ring]
  ring

lemma trunk_step (H : Growth p) (e : Inside r C E) (a : earlier r j)
    (g : 0 ≤ trunkCharge r C E) :
    0 ≤ trunkCharge r (addSplit p 0 C j) (addSplit (mask r p) 0 E j) ∧
    trunkCharge r (addSplit p 0 C j) (addSplit (mask r p) 0 E j) ≤ trunkCharge r C E := by
  let x := (pathInput p 0 C j (r.length+1)).1
  have h : trunkCharge r (addSplit p 0 C j) (addSplit (mask r p) 0 E j) =
      soft (p j) (x + spineSum C r) - soft (p j) (x + (E r).1) := by
    rw [trunkCharge,trunk_update _ _ a,at_ancestor _ _ _ a]
    simp only [evalPath,pushSoft,Prod.fst_sub,input_step _ _ _ a,Prod.fst_add,
      mask_on _ a.1,e.input p 0 a (Nat.lt_succ_self _)]
    unfold x; ring
  have z : x + (E r).1 ≤ x + spineSum C r := add_le_add_right (sub_nonneg.mp g) _
  rw [h]
  exact ⟨sub_nonneg.mpr ((soft_mono (H.pos _)).monotone z),
    (soft_short (H.pos _) z).trans_eq (add_sub_add_left_eq_sub _ _ _)⟩

theorem trunk_loss (H : Growth p) (g : ParentsFirst u) (b : ∀ i ∈ u, earlier i r)
    (v : ∀ j ∈ l, earlier r j) :
    let C := sweep p 0 0 (u++r::l)
    let E := sweep (mask r p) 0 0 (r::l)
    Inside r C E ∧ 0 ≤ trunkCharge r C E ∧
      trunkCharge r C E ≤ trunkCharge r (sweep p 0 0 (u++[r])) (sweep (mask r p) 0 0 [r]) := by
  induction l using List.reverseRecOn with
  | nil =>
    have e : Inside r (sweep p 0 0 u) 0 := by
      intro a ha
      rw [absent_zero p 0 (C:=0) rfl (fun m => (ha.2.asymm (b a m).2))]
      rfl
    dsimp only
    rw [sweep_append,sweep_cons,sweep_nil,sweep_cons,sweep_nil]
    refine ⟨e.step p 0 r,?_,le_rfl⟩
    have birth : bonus (mask r p) r = 0 := by
      simpa [pathInput,leaf,part] using root_input H r [] 0
    rw [trunkCharge,spine_birth,at_birth]
    simp only [pushSoft,leaf,Prod.fst_sub,children,birth,mask_on p (List.prefix_refl r)]
    linarith [(soft_mono (H.pos r)).monotone (always_nonneg H g r)]
  | append_singleton l j ih =>
    obtain ⟨e,a,d⟩ := ih (fun i m => v i (List.mem_append_left _ m))
    obtain ⟨x,y⟩ := trunk_step H e (v j (by simp)) a
    dsimp only
    rw [← List.cons_append,←List.append_assoc,sweep_append p 0 0 (u++_),sweep_append
      (mask r p) 0 0 (r::_),sweep_cons,sweep_nil,sweep_cons _ _ _ j,sweep_nil]
    exact ⟨e.step p 0 j,x,y.trans d⟩

#print axioms trunk_loss
end
end Ties
