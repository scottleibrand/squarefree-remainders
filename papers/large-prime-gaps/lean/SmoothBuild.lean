import SmoothExtend

namespace Protected.Plant
open Finset
noncomputable section

def P (i : ℕ) := Nat.nth Nat.Prime i
def base (k : ℕ) := ∏ i ∈ range k, P i

lemma prime (i) : (P i).Prime := Nat.prime_nth_prime i

lemma step (i : ℕ) : P (i+1) ≤ 2 * P i := by
  obtain ⟨q,hq,lt,le⟩ := Nat.exists_prime_lt_and_le_two_mul _ (prime i).ne_zero
  exact ((Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq).mpr lt).trans le

lemma strict : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma late {i : ℕ} (h : 3 ≤ i) : P i ≤ 2^i := by
  induction i, h using Nat.le_induction with
  | base => norm_num [P,Nat.nth_prime_three_eq_seven]
  | succ i _ ih =>
    rw [pow_succ']
    exact (step i).trans (Nat.mul_le_mul_left _ ih)

lemma spaces (i : ℕ) : P i - 1 ≤ 2^i := by
  by_cases h : 3 ≤ i
  · exact (Nat.sub_le ..).trans (late h)
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl <;>
    norm_num [P,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three,Nat.nth_prime_two_eq_five]

lemma free {q k : ℕ} (pr : q.Prime) (lt : ∀ i < k, P i < q) :
    q.Coprime (base k) := by
  apply Nat.Coprime.prod_right
  intro i hi
  exact (Nat.coprime_primes pr (prime i)).mpr (lt i (mem_range.mp hi)).ne'

theorem build (k : ℕ) : ∃ T S a, T.card = 2^k ∧ Block (base k) T S a := by
  induction k with
  | zero =>
    exact ⟨{1},∅,fun _ => 0,by simp,by constructor <;> simp [base]⟩
  | succ k ih =>
    obtain ⟨T,S,a,size,h⟩ := ih
    have room := (spaces k).trans_eq size.symm
    have cop := free (prime k) (fun _ h => strict h)
    obtain ⟨T',S',a',size',h'⟩ := grow h (prime k) cop room
    refine ⟨T',S',a', ?_,?_⟩
    · rw [size',size,pow_succ']
    simpa only [base,prod_range_succ] using h'

#print axioms build
end
end Protected.Plant
