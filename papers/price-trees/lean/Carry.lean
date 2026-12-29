import PathChange

/-! Transport of the tie signal in the actual price sweep. No dependence
on the total number of remaining updates, only on those inside v. -/
namespace Ties
open Finset
noncomputable section

def signal (w : Word) (n : ℕ) (t : ℝ) (C E : State) (k : Fin n) :=
  (delta w n C E k.val).2 / t

variable {p f : Word → ℝ} {C E : State} {w v : Word} {n : ℕ} {l : List Word}

theorem carry (H : Growth p) (hf : ∀ j, |f j| ≤ p j) (hn : n ≤ w.length)
    (hv : OnPath w n v) (s : Same C E) (u : Outside w n C E) (b : Safe p C)
    (later : ∀ j ∈ l, ¬OnPath w n j) (t : ℝ) :
    ∃ k ≤ (branch v l).length, Transport (signal w n t C E)
      (signal w n t (sweep p f C l) (sweep p f E l)) k := by
  induction l generalizing C E with
  | nil => exact ⟨0,le_rfl,.done _⟩
  | cons j l ih =>
    obtain ⟨k,hk,tr⟩ := ih (s.add p f j) (u.add p f j) (b.add H hf j)
      (fun a ha => later _ (List.mem_cons_of_mem _ ha))
    have out := later j List.mem_cons_self
    obtain ⟨M⟩ := meet_exists w n j
    rw [sweep_cons,sweep_cons]
    rcases M.left.eq_or_lt with e|e
    · have h := ((M.left_iff hv).mpr (hv.2.trans_le e.ge)).1
      refine ⟨k+1,?_,Transport.inner ?_ tr⟩
      · simpa [branch,h] using hk
      intro i
      refine ⟨_,(gate_limits (b.inputs H f j i.val)).1,?_⟩
      unfold signal
      rw [(u.off j).mix p f M hn out s,delta_zero _ _ _ (e.ge.trans (le_max_right _ _))]
      simp only [Prod.snd_zero,mul_zero,zero_add,mul_div_assoc]
    · refine ⟨k,hk.trans ?_,Transport.outer ?_ tr⟩
      · by_cases h : v <+: j <;> simp [branch,h]
      intro i
      have q := gate_limits (b.inputs H f j i.val)
      refine ⟨⟨max i.val M.d,max_lt i.isLt e⟩,gate ((pathInput p f C j i.val).1/p j),
        by linarith [q.1],by linarith [q.2],?_⟩
      unfold signal
      rw [(u.off j).mix p f M hn out s,add_div,mul_div_assoc,mul_div_assoc]
      
lemma Same.run (p f) (s : Same C E) (l : List Word) :
    Same (sweep p f C l) (sweep p f E l) := by
  induction l generalizing C E with
  | nil => exact s
  | cons j l ih => exact ih (s.add _ _ _)

lemma Outside.run (p f) (s : Outside w n C E) (l : List Word) :
    Outside w n (sweep p f C l) (sweep p f E l) := by
  induction l generalizing C E with
  | nil => exact s
  | cons j l ih => exact ih (s.add _ _ _)

lemma Outside.sum_change (s : Outside w n C E) (hn : n ≤ w.length)
    {V : Finset Word} (h : ∀ u, OnPath w n u → u ∈ V) (F : Word → Cell) :
    (∑ a ∈ V, (F a + E a)) - ∑ a ∈ V, (F a + C a) = delta w n C E 0 := by
  have sub : sectionAt w 0 n ⊆ V := fun u e => h u ((mem_section hn).mp e).1
  have eq : (∑ a ∈ sectionAt w 0 n, (E a - C a)) = ∑ a ∈ V, (E a-C a) := by
    apply sum_subset sub
    intro a _ e
    exact sub_eq_zero.mpr (s a fun q => e ((mem_section hn).mpr ⟨q,Nat.zero_le _⟩))
  simp only [sum_sub_distrib] at eq
  rw [sum_add_distrib,sum_add_distrib,add_sub_add_left_eq_sub,←eq,delta,part_sum hn,part_sum hn]

#print axioms carry
#print axioms Outside.sum_change
end
end Ties
