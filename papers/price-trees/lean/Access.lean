import Endpoints

/-! A free leaf has value at least (log 3 - log 2) times the
parent price once its parent is present. -/
namespace Ties
open Real Finset
noncomputable section
variable {p : Word → ℝ} {C : State} {a i j w : Word} {b : Bool} {l : List Word}

def spineSum (C : State) (w : Word) := (part C w 0 w.length).1 + (C w).1

lemma sum_to_child (C : State) (w : Word) (b : Bool) :
    (part C (w++[b]) 0 (w++[b]).length).1 = spineSum C w := by
  rw [spineSum,List.length_append,List.length_singleton,part,sum_Ico_succ_top (Nat.zero_le _)]
  have e : (∑ i ∈ Ico 0 w.length, C ((w++[b]).take i)) = part C w 0 w.length := by
    apply sum_congr rfl
    intro i hi
    rw [List.take_append_of_le_length (mem_Ico.mp hi).2.le]
  rw [e,List.take_append_of_le_length le_rfl,List.take_length,Prod.fst_add]

lemma always_nonneg (H : Growth p) (g : ParentsFirst l) (i : Word) :
    0 ≤ (pathInput p 0 (sweep p 0 0 l) i 0).1 := by
  cases i using List.reverseRecOn with
  | nil => simp [pathInput,leaf,bonus]
  | append_singleton w b =>
    rw [pathInput,Prod.fst_add,sum_to_child,spineSum]
    change 0 ≤ bonus p (w++[b]) + _
    rw [bonus_child]
    have hp := H.pos w
    have z := (exterior H 0 g w 0).1
    have u := (H.capped.decays 0 g w).1
    by_cases m : w ∈ l
    · have a : w ∈ branch w l := branch_mem.mpr ⟨m,List.prefix_refl _⟩
      have h : 1 ≤ (branch w l).length := List.length_pos_of_mem a
      have t : decay (branch w l).length ≤ 1/2 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans_eq (pow_one _)
      linarith [mul_le_mul_of_nonneg_left t hp.le,
        mul_le_mul_of_nonneg_right log_two_gt_d9.le hp.le]
    have t : decay (branch w l).length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [absent_zero _ _ rfl m,Prod.fst_zero]
    linarith [mul_le_mul_of_nonneg_left t hp.le,mul_le_mul_of_nonneg_right log_two_gt_d9.le hp.le]

lemma spine_birth (p C w) :
    spineSum (addSplit p 0 C w) w =
      soft (p w) (pathInput p 0 C w 0).1 - 2*log 2*p w := by
  rw [spineSum,part_path _ _ _ (Nat.zero_le _) le_rfl,evalPath,evalPath,input_band_end,at_birth]
  simp only [Prod.fst_sub,pushSoft,children]
  ring

lemma rise (H : Growth p) (s : Safe p C) (a : i ≠ j) :
    (C i).1 ≤ (addSplit p 0 C j i).1 := by
  by_cases e : i <+: j
  · exact (s.changed H (f:=0) (fun w => by simpa using (H.pos w).le)
      (earlier_iff.mpr ⟨e,a⟩)).1
  rw [away _ _ _ e]

lemma spine_survives (H : Growth p) (s : Safe p C) (g : ¬j <+: w) :
    spineSum C w ≤ spineSum (addSplit p 0 C j) w := by
  rw [spineSum,spineSum,part,part,Prod.fst_sum,Prod.fst_sum]
  apply add_le_add _ (rise H s (i:=w) (j:=j) (fun e => g (e ▸ List.prefix_refl _)))
  apply sum_le_sum
  intro i _
  exact rise H s (i:=w.take i) (j:=j) (fun e => g (e ▸ List.take_prefix _ _))

theorem spine_value (H : Growth p) (g : ParentsFirst l) (m : w ∈ l) :
    (log 3 - 2*log 2) * p w ≤ spineSum (sweep p 0 0 l) w := by
  induction l using List.reverseRecOn with
  | nil => simp at m
  | append_singleton l j ih =>
    rw [sweep_append,sweep_cons,sweep_nil]
    rcases List.mem_append.mp m with a|a
    · have h : ¬ j <+: w := by
        intro y
        have u : w ∈ branch j l := branch_mem.mpr ⟨a,y⟩
        rw [g.empty] at u; simp at u
      exact (ih g.init a).trans (spine_survives H (partial_safe H _) h)
    have eq := List.mem_singleton.mp a
    subst j
    rw [spine_birth]
    have v := (soft_mono (H.pos w)).monotone (always_nonneg H g.init w)
    have z : soft (p w) 0 = p w*log 3 := by norm_num [soft]
    rw [z] at v
    linarith

theorem input_lower (H : Growth p) (g : ParentsFirst l) (m : w ∈ l) (b : Bool) (k) :
    (log 3 - log 2)*p w ≤ bonus p (w++[b]) +
      (part (sweep p 0 0 l) (w++[b]) k (w++[b]).length).1 := by
  let C := sweep p 0 0 l
  let v := w++[b]
  have more : (part C v 0 v.length).1 ≤ (part C v k v.length).1 := by
    rcases le_total k v.length with e|e
    · rw [←part_split C v (Nat.zero_le k) e,Prod.fst_add]
      exact add_le_of_nonpos_left ((partial_safe H l).fst_hi _ _ _)
    rw [part_nil _ _ e]
    exact (partial_safe H l).fst_hi _ _ _
  unfold v C at more
  rw [sum_to_child] at more
  rw [bonus_child]
  linarith [spine_value H g m]

#print axioms input_lower
end
end Ties
