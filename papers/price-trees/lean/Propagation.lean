import Minkowski

/-! Later splits preserve a common lower bound on changes of all
ancestor suffix sums. Use this for both sorting and insertion. -/
namespace Ties
open Finset
noncomputable section
variable {p : Word → ℝ} {C E : State} {n k : ℕ} {w j i : Word} {l s : List Word}
  {b : ℝ}

theorem Outside.lower (H : Growth p) (h : Outside w n C E) (hn : n ≤ w.length)
    (d : ∀ k ≤ n, b ≤ (delta w n C E k).1)
    (u : ∀ a ∈ l, ¬OnPath w n a) :
    ∀ k ≤ n, b ≤ (delta w n (sweep p 0 C l) (sweep p 0 E l) k).1 := by
  induction l generalizing C E with
  | nil => exact d
  | cons j l ih =>
    rw [sweep_cons,sweep_cons]
    apply ih (h.add _ _ _) _ (fun a e => u a (List.mem_cons_of_mem _ e))
    intro k hk
    obtain ⟨M⟩ := meet_exists w n j
    rw [(h.off j).update p 0 M hn (u _ List.mem_cons_self) k,evalPath,evalPath,
      (h.off j).change p 0 M k]
    simp only [Prod.fst_add,Prod.fst_sub,pushSoft]
    apply le_trans (le_min (d _ (max_le hk M.left)) (d k hk))
    rw [←add_sub_assoc]
    exact prefix_keep (H.pos _) _ _ _

lemma Outside.sum_lower (H : Growth p) (h : Outside w n C E) (hn : n ≤ w.length)
    (d : ∀ k ≤ n, b ≤ (delta w n C E k).1)
    (u : ∀ a ∈ l, ¬OnPath w n a) {s : List Word}
    (c : ∀ a, a ∉ s → sweep p 0 C l a = 0)
    (e : ∀ a, a ∉ s → sweep p 0 E l a = 0) :
    b ≤ (∑ a ∈ s.toFinset, sweep p 0 E l a).1 - (∑ a ∈ s.toFinset, sweep p 0 C l a).1 := by
  have eq := diff_sum c e (h.run _ _ l) hn (fun _ => 0)
  simp only [zero_add] at eq
  rw [←Prod.fst_sub,eq]
  exact h.lower H hn d u 0 (Nat.zero_le _)

lemma double_change (p C) (M : Meeting i i.length j) (e : ¬ i <+: j) (h : k ≤ M.d) :
    (part (duo p 0 C i j) i k M.d).1 =
      bend (p j) (pathInput p 0 C j M.d).1
        (bend (p i) (pathInput p 0 C i M.d).1 (part C i k M.d).1) := by
  rw [duo,part_before _ M le_rfl,together _ _ _ _ h M.right,
      (private_input p 0 C e).input _ _ M le_rfl,
      ←part_before _ M le_rfl,together _ _ _ _ h M.left]
  rfl

lemma swap_benefit (H : Growth p) (C) (M : Meeting i i.length j) (e : ¬ i <+: j)
    (f : ¬ j <+: i) (t : p i ≤ p j) :
    ∀ k ≤ M.d, 0 ≤ (delta i M.d (duo p 0 C j i) (duo p 0 C i j) k).1 := by
  intro k h
  rw [delta,Prod.fst_sub,sub_nonneg,double_change _ _ M e h,
      part_before _ M le_rfl,part_before C M le_rfl]
  exact (double_change p C M.swap f h).le.trans (bend_order (H.pos _) t _ _ _)

theorem swap_sorted (H : Growth p) (e : ¬ i <+: j) (f : ¬ j <+: i) (t : p i ≤ p j)
    (later : ∀ a ∈ s, ¬ earlier a i) :
    (surplus p 0 (l++j::i::s)).1 ≤ (surplus p 0 (l++i::j::s)).1 := by
  obtain ⟨M⟩ := meet_exists i i.length j
  let C := sweep p 0 0 l
  have out : Outside i M.d (duo p 0 C j i) (duo p 0 C i j) :=
    fun a g => (duo_out p 0 C M e f a g).symm
  have eq : (l++j::i::s).toFinset = (l++i::j::s).toFinset := by ext; simp [or_left_comm]
  have z := out.sum_lower H M.left (swap_benefit H C M e f t)
    (l:=s) (fun a ha h => later a ha ⟨h.1,h.2.trans_le M.left⟩) (s:=l++i::j::s)
    (fun a ha => by
      have h : a ∉ l++j::i::s := fun g => ha (List.mem_toFinset.mp (eq ▸ List.mem_toFinset.mpr g))
      simpa only [sweep_append,sweep_cons,duo,C] using absent_zero p 0 (C:=0) rfl h)
    (fun a ha => by
      simpa only [sweep_append,sweep_cons,duo,C] using absent_zero p 0 (C:=0) rfl ha)
  rw [surplus,surplus,eq,sum_add_distrib,sum_add_distrib,Prod.fst_add,Prod.fst_add]
  simp only [sweep_append,sweep_cons]
  exact add_le_add_right (sub_nonneg.mp z) _

#print axioms Outside.sum_lower
#print axioms swap_sorted
end
end Ties
