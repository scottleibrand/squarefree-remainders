import LawScore

/-! Only count configurations whose final prime takes the product
past both cutoffs. Each deletion takes it back below the first one. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

variable {S : Finset ℕ}

def edge (T : ℕ) (A : Finset ℕ) := ∀ p ∈ A, rad (A.erase p) ≤ T
def late (T Y : ℕ) (A : Finset ℕ) := Y < rad A ∧ edge T A
def present (k : ℕ) (f : Masks) (A : Finset ℕ) (n : ℕ) :=
  ∀ q ∈ A, n%(q^k) ∈ f q

def tally (k : ℕ) (f : Masks) (T Y : ℕ) (A P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ U ∈ P.powerset, if late T Y (A ∪ U) ∧ present k f U n then (2:ℝ)^U.card else 0

def spill (k : ℕ) (f : Masks) (T Y : ℕ) (A P : Finset ℕ) (b : ℕ) (S : Finset ℕ) :=
  ∑ i ∈ S, tally k f T Y A P (b+i)

lemma spill_nn : 0 ≤ spill k f T Y A P b S :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by split <;> positivity))

lemma spill_large (h : late T Y A) : (S.card:ℝ) ≤ spill k f T Y A P b S := by
  have a (i : ℕ) : 1 ≤ tally k f T Y A P (b+i) := by
    unfold tally
    apply le_trans _ (single_le_sum (fun _ _ => by split <;> positivity)
      (mem_powerset.mpr (empty_subset P)))
    simp [h,present]
  have e := sum_le_sum (s:=S) (fun i _ => a i)
  simpa [spill] using e

lemma tally_step (k T Y n : ℕ) (f : Masks) (A : Finset ℕ) (out : p ∉ P) :
    tally k f T Y A (insert p P) n = tally k f T Y A P n +
      if n%(p^k) ∈ f p then 2*tally k f T Y (insert p A) P n else 0 := by
  unfold tally
  rw [sum_powerset_insert out]
  congr 1
  have e (U : Finset ℕ) : A ∪ insert p U = insert p A ∪ U := by ext; simp
  by_cases h : n%(p^k) ∈ f p
  · rw [ite_eq_left h,mul_sum]
    apply sum_congr rfl
    intro U hu
    have m : p ∉ U := fun t => out (mem_powerset.mp hu t)
    have v : present k f (insert p U) n ↔ present k f U n := by simp [present,h]
    simp only [e,v,card_insert_of_notMem m,pow_succ']
    rw [mul_ite,mul_zero]
  simp [present,h]

lemma spill_step (k T Y b : ℕ) (f : Masks) (A S : Finset ℕ) (out : p ∉ P) :
    spill k f T Y A (insert p P) b S = spill k f T Y A P b S +
      ∑ t ∈ f p, 2*spill k f T Y (insert p A) P b (slice k p b t S) := by
  unfold spill
  simp only [mul_sum]
  rw [split_sum b k p f S (fun i _ => 2*tally k f T Y (insert p A) P (b+i)),← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => tally_step _ _ _ _ _ _ out)

lemma new_edge (price : rad A ≤ T) (sorted : ∀ q ∈ A, p < q) :
    edge T (insert p A) := by
  have out : p ∉ A := fun t => (sorted p t).false
  intro q hq
  obtain rfl|u := mem_insert.mp hq
  · rwa [erase_insert out]
  rw [erase_insert_of_ne (sorted q u).ne,rad,prod_insert
    (show p ∉ A.erase q from fun t => out (mem_of_mem_erase t))]
  apply le_trans _ price
  exact (Nat.mul_le_mul_right _ (sorted q u).le).trans_eq (mul_prod_erase _ (fun x => x) u)

end
end PairBound.Law
