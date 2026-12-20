import TwinCRT

/-! Exact finite inclusion-exclusion. The final cardinalities use
the original squarefree predicate. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}

def Covers (P : Finset ℕ) (X : ℕ) := ∀ p : ℕ, p.Prime → p ≤ X → p ∈ P
def count (X h : ℕ) :=
  ((range X).filter fun i => Squarefree (1+i) ∧ Squarefree (h+1+i)).card

def test (n : ℕ) (A : Finset ℕ) : ℝ := if (rad A)^2 ∣ n then sign A else 0

lemma one_test (a : Primes P) (n : ℕ) :
    ∑ A ∈ P.powerset, test n A = if ∀ p ∈ P, ¬p^2 ∣ n then 1 else 0 := by
  induction P using Finset.induction_on with
  | empty => simp [test,sign,rad]
  | @insert p P hp ih =>
    have b := a.sub (subset_insert p P)
    have step (A) (ha : A ∈ P.powerset) :
        test n (insert p A) = if p^2 ∣ n then -test n A else 0 := by
      have sub := mem_powerset.mp ha
      have np : p ∉ A := fun h => hp (sub h)
      have e := (a.sub (insert_subset_insert p sub)).squares (n:=n)
      rw [forall_mem_insert,← (b.sub sub).squares] at e
      unfold test sign
      simp only [e,card_insert_of_notMem np,pow_succ (-1:ℝ)]
      by_cases d : p^2 ∣ n <;> by_cases f : rad A^2 ∣ n <;> simp [d,f]
    rw [sum_powerset_insert hp, sum_congr (s₁:=P.powerset) (s₂:=P.powerset) rfl step]
    simp only [forall_mem_insert]
    by_cases d : p^2 ∣ n <;> simp [d,ih b]

lemma test_squarefree (a : Primes P) (c : Covers P X) (np : 0 < n) (nx : n ≤ X) :
    ∑ A ∈ P.powerset, test n A = if Squarefree n then 1 else 0 := by
  rw [one_test a]
  apply if_congr _ rfl rfl
  rw [Nat.squarefree_iff_prime_squarefree]
  simp only [← sq]
  constructor
  · intro v p pp d
    exact v p (c p pp ((Nat.le_of_dvd np ((dvd_pow_self p (by decide : 2 ≠ 0)).trans d)).trans nx)) d
  exact fun v p hp => v p (a p hp)

def term (X h : ℕ) (z : Finset ℕ × Finset ℕ) :=
  sign z.1*sign z.2*((hits X h (rad z.1) (rad z.2)).card:ℝ)

theorem expand_count (a : Primes P) (c : Covers P (X+h)) :
    (count X h:ℝ) = ∑ z ∈ pairs P, term X h z := by
  let g (i : ℕ) (z : Finset ℕ × Finset ℕ) :=
    test (h+1+i) z.1 * test (1+i) z.2
  have e : (count X h:ℝ) = ∑ i ∈ range X, ∑ z ∈ pairs P, g i z := by
    unfold count
    rw [← sum_boole]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simp only [g,pairs,sum_product,← mul_sum,← sum_mul,
      test_squarefree a c (n:=h+1+i) (by omega) (by omega),
      test_squarefree a c (n:=1+i) (by omega) (by omega)]
    by_cases w : Squarefree (1+i) <;> by_cases r : Squarefree (h+1+i) <;> simp [w,r]
  rw [e,sum_comm]
  apply sum_congr rfl
  rintro ⟨A,B⟩ _
  calc
    _ = ∑ i ∈ range X, if (rad A)^2 ∣ h+1+i ∧ (rad B)^2 ∣ 1+i then sign A*sign B else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases w : (rad A)^2 ∣ h+1+i <;> by_cases r : (rad B)^2 ∣ 1+i <;> simp [g,test,w,r]
    _ = _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl

end
end PairBound.Correlation
