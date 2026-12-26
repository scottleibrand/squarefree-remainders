import AllRate

/-! Application to representations. The unconditional theorem separates
ordinary square divisors from active Wieferich square divisors. -/
namespace ShiftGap.Orders
open Finset Real Filter Branch Rankin
noncomputable section
open scoped Classical

def allPrimes : Family := fun _ => True
def nonW : Family := fun q => ¬ W q

/-- Each index i in this set represents the positive exponent 1+i. -/
def successes (n : ℕ) :=
  (range (length n)).filter (fun i => Squarefree (n-2^(1+i)))

theorem success_iff {i n : ℕ} :
    i ∈ successes n ↔ 2^(1+i) < n ∧ Squarefree (n-2^(1+i)) := by
  simp only [successes,mem_filter,mem_range,legal_iff]

theorem pass_eq {n : ℕ} (h : Odd n) :
    passes allPrimes (length n) n = successes n := by
  ext i
  rw [success_iff]
  constructor
  · intro hi
    obtain ⟨_,lt,no⟩ := mem_filter.mp hi
    refine ⟨lt,?_⟩
    by_contra ns
    obtain ⟨q,pr,hit,_⟩ := primeWitness h (by omega : 0 < 1+i) lt ns
    exact no q pr trivial hit
  rintro ⟨lt,sf⟩
  refine mem_filter.mpr ⟨mem_range.mpr (legal_iff.mpr lt),lt,?_⟩
  intro q pr _ hit
  have div := (Nat.modEq_iff_dvd' lt.le).mp hit
  rw [pow_two] at div
  exact Nat.squarefree_iff_prime_squarefree.mp sf q pr.1 div

/-- A short list of active Wieferich primes at an individual input.
No claims about their existence or absence are made by definition. -/
def heavy (X n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ q ∈ s, Allowed q ∧ W q ∧ relevant (length n) n q) ∧
    P s < 2^level X ∧ (2:ℝ)/3 < ∑ q ∈ s, 1/(ord q:ℝ)

theorem joint {q L n : ℕ} (h : W q) (hit : relevant L n q) :
    n^(q-1) ≡ 1 [MOD q^2] := by
  obtain ⟨i,hi⟩ := hit
  have eq : 2^(1+i) ≡ n [MOD q^2] := (mem_filter.mp hi).2
  apply (Nat.ModEq.pow (q-1) eq.symm).trans
  rw [← pow_mul,mul_comm,pow_mul]
  simpa using Nat.ModEq.pow (1+i) h

theorem light_bound {X n : ℕ} (no : ¬heavy X n) :
    localBound allPrimes (length n) (2^level X) n (3199/3200) := by
  intro s hs cheap
  have pr := fun q (hq : q ∈ s) => (hs q hq).1
  have sub : s.filter W ⊆ s := filter_subset ..
  have low : P (s.filter W) < 2^level X :=
    (prod_le_prod_of_subset_of_one_le sub (fun q hq _ => (pr q hq).1.pos)).trans_lt cheap
  have small : ∑ q ∈ s.filter W, 1/(ord q:ℝ) ≤ 2/3 := by
    by_contra! large
    exact no ⟨s.filter W,fun q hq => ⟨pr q (sub hq),(mem_filter.mp hq).2,
      (hs q (sub hq)).2.2⟩,low,large⟩
  have extraB : ∑ q ∈ s, extra q ≤ 2/3 := by rw [sum_filter] at small; exact small
  apply (sum_le_sum (fun q hq => majorant (pr q hq))).trans
  rw [sum_add_distrib]
  exact (add_le_add (base_bound pr) extraB).trans_eq (by norm_num)

theorem nonW_bound (L T n : ℕ) :
    localBound nonW L T n (3197/9600) := by
  intro s hs _
  apply le_trans _ ((base_bound (s:=s) (fun q hq => (hs q hq).1)).trans_eq
    (by norm_num : (8:ℝ)/25+(1/192+1/128) = 3197/9600))
  apply sum_le_sum
  intro q hq
  exact (majorant (hs q hq).1).trans_eq (by
    rw [extra,ite_eq_right (show ¬ W q from (hs q hq).2.1),add_zero])

/-- Unconditional. Outside this exceptional set, more than two-thirds of
all legal positive powers avoid every ordinary (non-Wieferich) odd prime square. -/
theorem ordinary_survivors {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ A : Finset ℕ, (∀ n ∈ A, n ≤ X) → (∀ n ∈ A, 0 < n) →
      (∀ n ∈ A, ((passes nonW (length n) n).card:ℝ) ≤ (length n:ℝ)*(2/3)) →
      (A.card:ℝ) ≤ D*(X:ℝ)^(2/3+ε) := by
  obtain ⟨D,hd,event⟩ := all_rate
    (by norm_num : (3197:ℝ)/9600+2/3 < 1) he
  refine ⟨D,hd,?_⟩
  filter_upwards [event] with X h
  exact fun A up pos low => h nonW A up pos (fun n _ => nonW_bound _ _ _) low

/-- Unconditional. An odd input with few representations must have an active
list of the specified kind, apart from a power-saving number of exceptions. -/
theorem many_except_heavy {η ε : ℝ} (how : η < 1/3200) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ A : Finset ℕ, (∀ n ∈ A, n ≤ X) → (∀ n ∈ A, Odd n) →
      (∀ n ∈ A, ¬heavy X n) →
      (∀ n ∈ A, ((successes n).card:ℝ) ≤ (length n:ℝ)*η) →
      (A.card:ℝ) ≤ D*(X:ℝ)^(2/3+ε) := by
  obtain ⟨D,hd,event⟩ := all_rate (by linarith : (3199:ℝ)/3200+η < 1) he
  refine ⟨D,hd,?_⟩
  filter_upwards [event] with X h
  intro A up odd low few
  exact h allPrimes A up (fun n hn => by obtain ⟨a,ha⟩ := odd n hn;omega)
    (fun n hn => light_bound (low n hn)) (fun n hn => by rw [pass_eq (odd n hn)];exact few n hn)

theorem not_heavy (hyp : WieferichBound) (X n : ℕ) : ¬heavy X n := by
  rintro ⟨s,hs,_,big⟩
  exact not_lt_of_ge (hyp s (fun q hq => ⟨(hs q hq).1,(hs q hq).2.1⟩)) big

/-- Conditional. A positive proportion of all legal exponents succeed. -/
theorem many_successes (hyp : WieferichBound) {η ε : ℝ} (how : η < 1/3200) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ A : Finset ℕ, (∀ n ∈ A, n ≤ X) → (∀ n ∈ A, Odd n) →
      (∀ n ∈ A, ((successes n).card:ℝ) ≤ (length n:ℝ)*η) →
      (A.card:ℝ) ≤ D*(X:ℝ)^(2/3+ε) := by
  obtain ⟨D,hd,event⟩ := many_except_heavy how he
  refine ⟨D,hd,?_⟩
  filter_upwards [event] with X h
  exact fun A up odd few => h A up odd (fun n _ => not_heavy hyp X n) few

end
end ShiftGap.Orders
