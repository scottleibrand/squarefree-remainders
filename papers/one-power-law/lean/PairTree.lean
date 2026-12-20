import PairBurst
import ManyBound

/-! Combine the cluster estimate with the fractional stopped tree.
The list need not be made of powers. Its offsets must be distinct
and fit in the stated window. -/
namespace ShiftGap.Rankin
open Finset Branch PairBound
open scoped Classical
noncomputable section

def clear (v : Shifts) (G : Family) (L n : ℕ) :=
  (range L).filter (fun i => ∀ q, Allowed q → G q → ¬obstructs v n q i)

/-- Every cheap partial list leaves a fixed fraction of the tests still
needing a fresh prime. The list does not depend on a choice of witnesses. -/
def demand (v : Shifts) (G : Family) (L T n : ℕ) (δ : ℝ) :=
  ∀ s : Finset ℕ, (∀ q ∈ s, Allowed q) → (∀ q ∈ s, G q) → P s < T →
    ((clear v G L n).card:ℝ) + L*δ ≤ (untouched v L n s).card

variable {v : Shifts} {L R n k j : ℕ} {δ ε : ℝ} {G : Family} {A F : Finset ℕ}

lemma covered (cap : ∀ i < L, v i ≤ R) (inj : Set.InjOn v ↑(range L))
    (G : Family) (k n : ℕ) (s : Finset ℕ) :
    (untouched v L n s).card ≤ (clear v G L n).card +
      ((untouched v L n s).filter (needed v G (R^(6*k)) n)).card + (marked k R n).card := by
  let I := untouched v L n s
  let D := I.filter (needed v G (R^(6*k)) n)
  let M := (range L).filter (fun i => v i ∈ marked k R n)
  have m : M.card ≤ (marked k R n).card := card_le_card_of_injOn v
    (fun i hi => (mem_filter.mp hi).2)
    (fun i hi t ht => inj (mem_filter.mp hi).1 (mem_filter.mp ht).1)
  have sub : I ⊆ clear v G L n ∪ D ∪ M := by
    intro i h
    have rng := (mem_filter.mp h).1
    by_cases e : ∀ q, Allowed q → G q → ¬obstructs v n q i
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨rng,e⟩))
    push Not at e
    obtain ⟨q,hq,gq,hit⟩ := e
    rcases le_or_gt q (R^(6*k)) with low|high
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,q,low,hq,gq,hit⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨rng,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.zero_le _,cap _ (mem_range.mp rng)⟩,q,hq.1,high,hit⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) m))

lemma fresh (cap : ∀ i < L, v i ≤ R) (inj : Set.InjOn v ↑(range L))
    (ok : demand v G L (R^(12*k)) n δ)
    (sparse : (marked k R n).card ≤ 6*k)
    (enough : ((6*k:ℕ):ℝ) < L*(δ/2)) (dp : 0 < δ) :
    thick v G L (R^(6*k)) (R^(12*k)) (δ/2) n := by
  intro s hs sel small
  have e := ok s (fun q hq => (hs q hq).1) sel small
  let I := untouched v L n s
  let D := I.filter (needed v G (R^(6*k)) n)
  have a : (I.card:ℝ) ≤ (clear v G L n).card + (D.card:ℝ) + ((6*k:ℕ):ℝ) :=
    by exact_mod_cast (covered cap inj G k n s).trans (Nat.add_le_add_left sparse _)
  have lt : (L:ℝ)*(δ/2) < D.card := by
    change _ ≤ (I.card:ℝ) at e
    linarith
  have pos : 0 < D.card := by
    exact_mod_cast lt_of_le_of_lt (by positivity : 0 ≤ (L:ℝ)*(δ/2)) lt
  have le : I.card ≤ L := (card_le_card (filter_subset ..)).trans_eq (card_range L)
  exact ⟨(card_pos.mp pos).mono (filter_subset ..),
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (by positivity : 0 ≤ δ/2)).trans lt.le⟩

theorem combined (s : Strong k j R) (kp : 2 ≤ k) (he : 0 ≤ ε) (dp : 0 < δ)
    (ok : thin F (1+ε) (δ/2)) (cap : ∀ i < L, v i ≤ R) (inj : Set.InjOn v ↑(range L))
    (enough : ((6*k:ℕ):ℝ) < L*(δ/2))
    (blk : ∀ n ∈ A, Block k R n) (need : ∀ n ∈ A, demand v G L (R^(12*k)) n δ) :
    (A.card:ℝ) ≤ (R:ℝ)^(18*k+23) + price (R^(30*k)) (R^(6*k)) (R^(12*k)) ε *
      cost F^F.card := by
  have rp : 0 < R := (show 0 < 128 by decide).trans_le s.large
  let D := A.filter (fun n => 6*k < (marked k R n).card)
  let E := A.filter (fun n => ¬6*k < (marked k R n).card)
  have d : D.card ≤ R^(18*k+23) := burst_count s kp
    (fun n h => blk n (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have e := many_tree (B:=R^(6*k)) (T:=R^(12*k)) he (by positivity) ok
    (by positivity) ∅ E (by simp [valid]) (G:=G) (by simp)
    (by rw [P,prod_empty];exact Nat.mul_pos (by positivity) (by positivity)) (by simp [Pattern])
    (fun n h => (blk n (mem_filter.mp h).1).2) (v:=v) (L:=L)
    (fun n h => fresh cap inj (need n (mem_filter.mp h).1)
      (le_of_not_gt (mem_filter.mp h).2) enough dp)
  rw [empty] at e
  have id : A.card = D.card + E.card := (card_filter_add_card_filter_not ..).symm
  rw [id,Nat.cast_add]
  exact add_le_add (by exact_mod_cast d) e

end
end ShiftGap.Rankin
