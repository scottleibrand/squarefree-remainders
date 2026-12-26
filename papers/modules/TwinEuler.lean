import TwinExpand

/-! Multiplying one local factor corresponds to four ways to include a
prime in the ordered pair of subsets. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}

def factor (h p : ℕ) : ℝ := 1 - (if p^2 ∣ h then 1 else 2) / (p:ℝ)^2
def weight (h : ℕ) (A B : Finset ℕ) := sign A*sign B*prob h A B
def product (h : ℕ) (P : Finset ℕ) := ∏ p ∈ P, factor h p

lemma four (a : p ∉ A) (b : p ∉ B) (h : ℕ) :
    weight h A B + weight h A (insert p B) +
      (weight h (insert p A) B + weight h (insert p A) (insert p B)) =
      factor h p * weight h A B := by
  have e1 : valid h (insert p A) B ↔ valid h A B := by
    have t : insert p A ∩ B = A ∩ B := by grind
    unfold valid; rw [t]
  have e2 : valid h A (insert p B) ↔ valid h A B := by
    have t : A ∩ insert p B = A ∩ B := by grind
    unfold valid; rw [t]
  have e3 : valid h (insert p A) (insert p B) ↔ p^2 ∣ h ∧ valid h A B := by
    have t : insert p A ∩ insert p B = insert p (A ∩ B) := by grind
    unfold valid; rw [t,forall_mem_insert]
  have u1 : insert p A ∪ B = insert p (A ∪ B) := by grind
  have u2 : A ∪ insert p B = insert p (A ∪ B) := by grind
  have u3 : insert p A ∪ insert p B = insert p (A ∪ B) := by grind
  have c : p ∉ A ∪ B := by simp [a,b]
  have s (A) (e : p ∉ A) : sign (insert p A) = -sign A := by
    simp [sign,card_insert_of_notMem e,pow_succ]
  have u : rad (insert p (A ∪ B)) = p * rad (A ∪ B) := prod_insert c
  simp only [weight,prob,factor,e1,e2,e3,u1,u2,u3,u,s A a,s B b,Nat.cast_mul,
    mul_pow,mul_inv,div_eq_mul_inv]
  by_cases v : valid h A B <;> by_cases d : p^2 ∣ h <;> simp [v,d] <;> ring

lemma expand_product (h : ℕ) (P : Finset ℕ) :
    product h P = ∑ z ∈ pairs P, weight h z.1 z.2 := by
  simp only [product,pairs,sum_product]
  induction P using Finset.induction_on with
  | empty => simp [weight,sign,prob,valid,rad]
  | @insert p P hp ih =>
    rw [prod_insert hp,ih]
    simp only [sum_powerset_insert hp,mul_sum]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro A ha
    have a : p ∉ A := fun e => hp (mem_powerset.mp ha e)
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro B hb
    exact (four a (fun e => hp (mem_powerset.mp hb e)) h).symm

end
end PairBound.Correlation
