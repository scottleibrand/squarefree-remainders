import BoxGroups
namespace Protected
open Finset
noncomputable section

def axes (M : Finset Mark) := (M.image Prod.fst).filter (fun p => 3 ≤ p)
def slots (M : Finset Mark) (p : ℕ) := (atPrime M p).card / (p-1)
def commonOdd (M : Finset Mark) := ∏ p ∈ axes M, p ^ slots M p

theorem odd_budget (M : Finset Mark) :
    (∑ p ∈ axes M, (p-1) * slots M p) ≤ M.card := by
  have e : M.card = ∑ p ∈ M.image Prod.fst, (atPrime M p).card :=
    card_eq_sum_card_fiberwise (f:=Prod.fst) (fun m h => mem_image_of_mem _ h)
  refine le_trans ?_ e.ge
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show axes M ⊆ M.image Prod.fst from
    filter_subset ..) (fun _ _ _ => Nat.zero_le _))
  exact sum_le_sum fun p _ => Nat.mul_div_le _ _

lemma commonOdd_pos (M : Finset Mark) : 0 < commonOdd M :=
  prod_pos (fun p h => pow_pos (by have := (mem_filter.mp h).2; omega) _)

lemma commonOdd_le (M : Finset Mark) : commonOdd M ≤ 2^M.card := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (odd_budget M))
  rw [←Finset.prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro p h
  have g : 3 ≤ p := (mem_filter.mp h).2
  have le : p ≤ 2^(p-1) := by have := Nat.lt_two_pow_self (n:=p-1); omega
  rw [pow_mul]
  exact Nat.pow_le_pow_left le _

lemma odd_form {M : Finset Mark} {d i : ℕ} (hd : d ≠ 0) (small : efficient M i d) :
    ∃ r : ℕ, 0 < r ∧ r ∣ commonOdd M ∧ d = 2^(i+1)*r := by
  let P := d.primeFactors.erase 2
  have fact (p : ℕ) (h : p ∈ P) : p ∈ axes M ∧ d.factorization p ≤ slots M p := by
    obtain ⟨ne,mem⟩ := mem_erase.mp h
    have pr := (Nat.prime_of_mem_primeFactors mem).two_le
    have pos : 0 < d.factorization p := Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp (show p ∈ d.factorization.support from mem))
    have t := small.2 p mem ne
    have pop : 0 < (atPrime M p).card :=
      lt_of_lt_of_le (Nat.mul_pos (by omega) pos) t
    obtain ⟨u,hu⟩ := card_pos.mp pop
    obtain ⟨v,f⟩ := mem_filter.mp hu
    refine ⟨mem_filter.mpr ⟨mem_image.mpr ⟨u,v,f⟩,by omega⟩,
      (Nat.le_div_iff_mul_le (by omega : 0 < p-1)).mpr ?_⟩
    rwa [Nat.mul_comm]
  have dv : ∀ U ⊆ P, (∏ p ∈ U, p^d.factorization p) ∣ ∏ p ∈ U, p^slots M p := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert p U hp ih =>
      intro sub
      rw [prod_insert hp,prod_insert hp]
      exact Nat.mul_dvd_mul (pow_dvd_pow p (fact p (sub (mem_insert_self ..))).2)
        (ih (fun _ h => sub (mem_insert_of_mem h)))
  have mem : 2 ∈ d.primeFactors := Finsupp.mem_support_iff.mpr (by rw [small.1]; omega)
  refine ⟨∏ p ∈ P, p^d.factorization p, prod_pos (fun p h =>
    pow_pos (Nat.prime_of_mem_primeFactors (mem_erase.mp h).2).pos _),?_,?_⟩
  · exact (dv P (Subset.refl _)).trans (prod_dvd_prod_of_subset _ _ _ (fun p h => (fact p h).1))
  calc
    d = _ := split_mod hd
    _ = _ := by rw [←mul_prod_erase _ _ mem,small.1]

#print axioms odd_form
end
end Protected
