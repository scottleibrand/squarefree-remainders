import ReserveBudget
import StopBound

/-! Fractional success counts with an adjustable family of odd primes.
The branch can discard inputs that succeed at the chosen exponent since
a fixed fraction of each population suffices for the induction. -/
namespace ShiftGap.Rankin
open Finset Real Branch
noncomputable section
open scoped Classical

abbrev Family := ℕ → Prop

def untouched (v : Shifts) (L n : ℕ) (s : Finset ℕ) :=
  (range L).filter (fun i => ∀ q ∈ s, ¬ obstructs v n q i)

def needed (v : Shifts) (G : Family) (B n i : ℕ) :=
  ∃ q ≤ B, Allowed q ∧ G q ∧ obstructs v n q i

def thick (v : Shifts) (G : Family) (L B T : ℕ) (β : ℝ) (n : ℕ) :=
  ∀ s : Finset ℕ, valid B s → (∀ q ∈ s, G q) → P s < T →
    (untouched v L n s).Nonempty ∧
    (untouched v L n s).card * β ≤
      (((untouched v L n s).filter (needed v G B n)).card:ℝ)

lemma common {A s : Finset ℕ} (pat : Pattern s A) (v : Shifts) (L : ℕ)
    {n m : ℕ} (hn : n ∈ A) (hm : m ∈ A) :
    untouched v L n s = untouched v L m s := by
  unfold untouched
  apply filter_congr
  intro i _
  constructor
  · intro a q hq hit
    exact a q hq (Nat.ModEq.trans hit (pat m hm n hn q hq))
  intro a q hq hit
  exact a q hq (Nat.ModEq.trans hit (pat n hn m hm q hq))

theorem many_tree {v : Shifts} {X L B T : ℕ} {F : Finset ℕ} {ε β : ℝ} {G : Family}
    (he : 0 ≤ ε) (hp : 0 < β) (ok : thin F (1+ε) β) (ht : 0 < T)
    (s A : Finset ℕ) (hs : valid B s) (sel : ∀ q ∈ s, G q) (lim : P s ≤ B*T)
    (pat : Pattern s A) (hx : ∀ n ∈ A, n ≤ X)
    (hard : ∀ n ∈ A, thick v G L B T β n) :
    (A.card:ℝ) ≤ price X B T ε * bill F (1+ε) s := by
  have p0 : 0 ≤ price X B T ε := by unfold price;positivity
  by_cases lo : T ≤ P s
  · apply (one_class (fun q hq => (hs q hq).1) pat hx).trans
    apply (paid he ht lo lim).trans
    apply mul_le_mul_of_nonneg_left _ p0
    exact le_mul_of_one_le_right (by unfold w;positivity) (fund_one ..)
  have small : P s < T := lt_of_not_ge lo
  by_cases ha : A.Nonempty
  · obtain ⟨m,hm⟩ := ha
    have ne := (hard m hm s hs sel small).1
    have freq (n : ℕ) (hn : n ∈ A) :
        (untouched v L m s).card*β ≤
        (((untouched v L m s).filter (needed v G B n)).card:ℝ) := by
      rw [common pat v L hm hn]
      exact (hard n hn s hs sel small).2
    obtain ⟨i,hi,keep⟩ := column ne _ freq
    let S := (Ioc 0 B).filter (fun q => Allowed q ∧ G q ∧ q ∉ s)
    let V := fun q => A.filter (fun n => obstructs v n q i)
    have cov : ∀ n ∈ A.filter (fun n => needed v G B n i), ∃ q ∈ S, n ∈ V q := by
      intro n hn
      obtain ⟨a,q,b,qr,gq,hit⟩ := mem_filter.mp hn
      have miss := (mem_filter.mp ((common pat v L hm a) ▸ hi : i ∈ untouched v L n s)).2
      exact ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨qr.1.pos,b⟩,qr,gq,
        fun mem => miss q mem hit⟩,mem_filter.mpr ⟨a,hit⟩⟩
    have child (q : ℕ) (hq : q ∈ S) :
        ((V q).card:ℝ) ≤ price X B T ε * bill F (1+ε) (insert q s) := by
      obtain ⟨mem,pr,gq,fresh⟩ := mem_filter.mp hq
      have b := (mem_Ioc.mp mem).2
      have eq : P (insert q s) = q * P s := prod_insert fresh
      have up : P (insert q s) ≤ B*T := by rw [eq];exact Nat.mul_le_mul b small.le
      have gr : P s < P (insert q s) := by
        rw [eq];exact lt_mul_of_one_lt_left (pos hs) pr.1.one_lt
      have ht' : valid B (insert q s) := by
        intro p h
        rcases mem_insert.mp h with heq|old
        · exact heq ▸ (show Allowed q ∧ q ≤ B from ⟨pr,b⟩)
        exact hs p old
      have sub : V q ⊆ A := filter_subset ..
      have np : Pattern (insert q s) (V q) := by
        intro n hn m hm p h
        rcases mem_insert.mp h with eqp|old
        · subst p
          exact Nat.ModEq.trans (Nat.ModEq.symm (mem_filter.mp hn).2) (mem_filter.mp hm).2
        exact pat n (sub hn) m (sub hm) p old
      exact many_tree he hp ok ht _ _ ht' (by simpa only [forall_mem_insert] using And.intro gq sel) up np
        (fun n hn => hx n (sub hn)) (fun n hn => hard n (sub hn))
    apply le_of_mul_le_mul_right _ hp
    calc
      _ ≤ ∑ q ∈ S, ((V q).card:ℝ) := keep.trans (coverCard V cov)
      _ ≤ ∑ q ∈ S, price X B T ε * bill F (1+ε) (insert q s) := sum_le_sum child
      _ ≤ _ := by
        rw [← mul_sum,mul_assoc]
        exact mul_le_mul_of_nonneg_left (thin_bound ok
          (fun _ hq => (mem_filter.mp hq).2.2.2)) p0
  rw [not_nonempty_iff_eq_empty.mp ha,card_empty,Nat.cast_zero]
  exact mul_nonneg p0 (bill_nn ..)
termination_by T - P s
decreasing_by omega

end
end ShiftGap.Rankin
