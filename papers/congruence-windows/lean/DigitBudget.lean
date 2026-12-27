import DigitWalsh

/-! Sum all orders of mixed differences without a bound on the number
of primes. Removing one of k factors accounts for the k in k!. -/
namespace DigitCost
open Finset
noncomputable section
variable {I : Type} [DecidableEq I] (w : I → ℝ)

def term (S : Finset I) : ℝ := (S.card.factorial:ℝ) * ∏ i ∈ S, w i
def pot (Q : Finset I) := ∑ S ∈ Q.powerset, term w S

lemma drop (S : Finset I) (h : S.Nonempty) :
    term w S = ∑ i ∈ S, w i * term w (S.erase i) := by
  have eq (i) (hi : i ∈ S) :
      w i * term w (S.erase i) = ((S.card-1).factorial:ℝ) * ∏ j ∈ S, w j := by
    rw [term,card_erase_of_mem hi,mul_left_comm, mul_prod_erase _ _ hi]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,← mul_assoc,term]
  have ca : (S.card.factorial:ℝ) = S.card * ((S.card-1).factorial:ℝ) := by
    have v : 0 < S.card := card_pos.mpr h
    have z := Nat.factorial_succ (S.card-1)
    rw [Nat.sub_add_cancel v] at z
    exact_mod_cast z
  rw [ca]

variable {w} {Q : Finset I}

theorem all_differences (pos : ∀ i ∈ Q, 0 ≤ w i)
    (limit : (∑ i ∈ Q, w i) ≤ 1/2) : pot w Q ≤ 2 := by
  have nn (S) (h : S ⊆ Q) : 0 ≤ term w S :=
    mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i hi => pos i (h hi))
  have np : 0 ≤ pot w Q := sum_nonneg fun _ h => nn _ (mem_powerset.mp h)
  let f (i : I) (S : Finset I) := if i ∈ S then w i * term w (S.erase i) else 0
  have pay (S) (h : S ∈ Q.powerset) :
      term w S = (if S = ∅ then 1 else 0) + ∑ i ∈ Q, f i S := by
    have sub := mem_powerset.mp h
    rcases S.eq_empty_or_nonempty with e|e
    · simp [e,term,f]
    rw [ite_eq_right e.ne_empty,zero_add,drop w S e]
    unfold f
    rw [← sum_filter]
    have eq : Q.filter (fun i => i ∈ S) = S := by ext i; simp; exact fun h => sub h
    rw [eq]
  have per (i) (hi : i ∈ Q) :
      ∑ S ∈ Q.powerset, f i S ≤ w i * pot w Q := by
    unfold f pot
    rw [← sum_filter, mul_sum]
    apply sum_le_sum_of_injOn (fun S => S.erase i)
    · intro S hS T hT eq
      exact (insert_erase (mem_filter.mp hS).2).symm.trans
        ((congrArg (insert i) eq).trans (insert_erase (mem_filter.mp hT).2))
    · intro S hS
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
      exact mem_powerset.mpr ((erase_subset ..).trans (mem_powerset.mp (mem_filter.mp hT).1))
    · exact fun _ _ => le_rfl
    · exact fun S hS _ => mul_nonneg (pos i hi) (nn S (mem_powerset.mp hS))
  have total : pot w Q ≤ 1 + (∑ i ∈ Q, w i) * pot w Q := by
    conv_lhs => unfold pot
    rw [sum_congr rfl pay,sum_add_distrib,sum_comm (s:=Q.powerset) (t:=Q),
      sum_ite_eq',sum_mul]
    have zero : (∅ : Finset I) ∈ Q.powerset := by simp
    rw [ite_eq_left zero]
    exact add_le_add le_rfl (sum_le_sum per)
  linarith only [total,mul_le_mul_of_nonneg_right limit np]

#print axioms all_differences
end
end DigitCost
