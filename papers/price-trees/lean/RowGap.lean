import Signal

/-! Pointwise lower bound for the derivative jump in an actual test,
including tests projected to a proper branch. Missing ancestors have
zero coefficient. -/
namespace Ties
open Finset
noncomputable section
variable {p f : Word → ℝ} {C E : State} {v i j a : Word} {D N n : ℕ} {l s : List Word}

lemma zero_stays (p f : Word → ℝ) (e : C a = 0) (h : a ≠ j) :
    addSplit p f C j a = 0 := by
  by_cases ha : a <+: j
  · have he := earlier_iff.mpr ⟨ha,h⟩
    rw [at_ancestor _ _ _ he,evalPath,evalPath,input_step _ _ _ he,e,add_zero,sub_self]
  rw [away _ _ _ ha,e]

lemma absent_zero (p f : Word → ℝ) (e : C a = 0) (h : a ∉ l) :
    sweep p f C l a = 0 := by
  induction l generalizing C with
  | nil => exact e
  | cons j l ih =>
    rw [List.mem_cons,not_or] at h
    exact ih (zero_stays p f e h.1) h.2

lemma diff_sum (hz : ∀ a, a ∉ l → C a = 0) (he : ∀ a, a ∉ l → E a = 0)
    (h : Outside i n C E) (hn : n ≤ i.length) (F : Word → Cell) :
    (∑ u ∈ l.toFinset, (F u + E u)) - ∑ u ∈ l.toFinset, (F u + C u) = delta i n C E 0 := by
  let S := l.toFinset ∪ sectionAt i 0 n
  have eq : ∑ a ∈ l.toFinset, (E a - C a) = ∑ a ∈ S, (E a - C a) := by
    apply sum_subset subset_union_left
    intro a _ e
    rw [List.mem_toFinset] at e
    rw [he _ e,hz _ e,sub_self]
  have sub (a) (e : OnPath i n a) : a ∈ S :=
    mem_union_right _ ((mem_section hn).mpr ⟨e,Nat.zero_le _⟩)
  have big := h.sum_change hn sub F
  rw [sum_add_distrib,sum_add_distrib,add_sub_add_left_eq_sub] at big ⊢
  rw [← sum_sub_distrib,eq,sum_sub_distrib,big]

theorem PairAt.row_gap (H : Growth p) (P : PairAt p v D i j)
    (nd : (l++i::j::s).Nodup)
    (prev : ∀ a, earlier a i → v <+: a → a ∈ l)
    (clean : ∀ a ∈ l, ¬i <+: a) (later : ∀ a ∈ s, ¬earlier a i)
    (size : #(cut v (l++i::j::s).toFinset) ≤ N) :
    contrast D N ≤ row p (l++j::i::s) i - row p (l++i::j::s) i := by
  obtain ⟨M⟩ := meet_exists i i.length j
  let g := bump p i
  let C := sweep p g 0 l
  have early (a) (e : OnPath i M.d a) : earlier a i := ⟨e.1,e.2.trans_le M.left⟩
  have lo : #(cut v l.toFinset) ≤ N := by
    refine (card_le_card ?_).trans size
    intro a e
    simp only [mem_cut,List.mem_toFinset,List.mem_append] at e ⊢
    exact ⟨Or.inl e.1,e.2⟩
  have hi := branch_bound (List.prefix_refl v) (l:=s)
    (nd.of_append_right.of_cons.of_cons) (fun a h => List.mem_append_right l
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) size
  let k : Fin M.d := ⟨0,lt_of_le_of_lt (Nat.zero_le _) (P.shared H M).2⟩
  have gap := P.strength H M nd.of_append_left (fun a e => prev a (early a e))
    clean (fun a e h => later a e (early _ h)) lo hi k
  have eq : (l++j::i::s).toFinset = (l++i::j::s).toFinset := by
    ext; simp only [List.mem_toFinset,List.mem_append,List.mem_cons]; tauto
  have out := (duo_out p g C M (P.separate H).1 (P.separate H).2).run p g s
  have z (a) (ha : a ∉ l++i::j::s) : sweep p g (duo p g C i j) s a = 0 := by
    simpa only [sweep_append,sweep_cons,duo,C] using absent_zero p g (C:=0) rfl ha
  have z' (a) (ha : a ∉ l++i::j::s) : sweep p g (duo p g C j i) s a = 0 := by
    have na : a ∉ l++j::i::s := fun e => ha (List.mem_toFinset.mp (eq ▸ List.mem_toFinset.mpr e))
    simpa only [sweep_append,sweep_cons,duo,C] using absent_zero p g (C:=0) rfl na
  have d := diff_sum z z' out M.left (freeTerm p g)
  change contrast D N ≤ (surplus p g (l++j::i::s)).2 / p i - (surplus p g (l++i::j::s)).2 / p i
  rw [←sub_div,← Prod.snd_sub]
  have e : surplus p g (l++j::i::s) - surplus p g (l++i::j::s) =
      delta i M.d (sweep p g (duo p g C i j) s) (sweep p g (duo p g C j i) s) 0 := by
    rw [surplus,surplus,eq]
    simp only [sweep_append,sweep_cons]
    exact d
  rw [e]
  exact gap

#print axioms absent_zero
#print axioms PairAt.row_gap
end
end Ties
