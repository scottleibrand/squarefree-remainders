import Decay

/-! Replacing exterior prices by zero affects the branch root,
but the values strictly below that root are unchanged. -/
namespace Ties
open Finset Real
noncomputable section
variable {p f : Word → ℝ} {r j a : Word} {C E : State} {k : ℕ} {l : List Word}

def Inside (r : Word) (C E : State) := ∀ a, earlier r a → (E a).1 = (C a).1

lemma Inside.input (e : Inside r C E) (p f : Word → ℝ) (u : earlier r j)
    (g : r.length < k) :
    (pathInput (mask r p) 0 E j k).1 = (pathInput p f C j k).1 := by
  simp only [pathInput,leaf,Prod.fst_add,masked_bonus p u,part,Prod.fst_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have z := mem_Ico.mp hi
  exact e _ ⟨under_take u.1 (g.le.trans z.1),by rw [List.length_take_of_le z.2.le]; omega⟩

lemma Inside.step (e : Inside r C E) (p f j) :
    Inside r (addSplit p f C j) (addSplit (mask r p) 0 E j) := by
  intro a h
  by_cases m : a <+: j
  · have u : earlier r j := ⟨h.1.trans m,h.2.trans_le m.length_le⟩
    rcases eq_or_ne a j with rfl|ne
    · rw [at_birth,at_birth]
      simp only [pushSoft,leaf,children,Prod.fst_sub,masked_bonus p h,mask_on p h.1]
    have v := earlier_iff.mpr ⟨m,ne⟩
    rw [at_ancestor _ _ _ v,at_ancestor _ _ _ v]
    simp only [evalPath,pushSoft,Prod.fst_sub,mask_on p u.1,e.input p f u h.2,
      e.input p f u (Nat.lt_succ_of_lt h.2)]
  rw [away _ _ _ m,away _ _ _ m,e a h]

theorem inside (p f r l) :
    Inside r (sweep p f 0 l) (sweep (mask r p) 0 0 l) := by
  induction l using List.reverseRecOn with
  | nil => exact fun _ _ => rfl
  | append_singleton l j ih =>
    rw [sweep_append,sweep_append,sweep_cons,sweep_cons,sweep_nil,sweep_nil]
    exact ih.step _ _ _

lemma split_at (p f C) (e : earlier r j) (h : k ≤ r.length) :
    pathInput p f C j k = pathInput p f C j (r.length+1) + C r + part C r k r.length := by
  have b : part C r k r.length = part C j k r.length :=
    sum_congr rfl fun i hi => congrArg C (through e.1 (mem_Ico.mp hi).2.le)
  rw [←input_step _ _ _ e,b,pathInput,pathInput,←part_split C j h e.2.le]
  abel

lemma masked_ext (H : Growth p) (l : List Word) (r : Word) (k : ℕ) :
    part (sweep (mask r p) 0 0 l) r k r.length = 0 := by
  apply sum_eq_zero
  intro i hi
  apply (masked H r).no_state
  intro z
  have h := z.length_le
  have a := (mem_Ico.mp hi).2
  rw [List.length_take_of_le a.le] at h
  omega

lemma root_input (H : Growth p) (r : Word) (l : List Word) (k : ℕ) :
    (pathInput (mask r p) 0 (sweep (mask r p) 0 0 l) r k).1 = 0 := by
  rw [pathInput,masked_ext H,add_zero]
  change bonus (mask r p) r = 0
  cases r using List.reverseRecOn with
  | nil => simp [bonus]
  | append_singleton a b =>
    have h : ¬ a++[b] <+: a := by intro h; simpa using h.length_le
    rw [bonus_child,mask,ite_eq_right h,mul_zero]

#print axioms inside
end
end Ties
