import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A small input for the local product estimate, using just the factorial. -/
namespace Protected
open Real Finset
noncomputable section

theorem log_sum (n : ℕ) (hn : n ≠ 0) :
    (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p) = log n := by
  have z : ∏ p ∈ n.primeFactors, (p:ℝ) ^ n.factorization p = n := by
    exact_mod_cast (show ∏ p ∈ n.primeFactors, p ^ n.factorization p = n from
      Nat.prod_factorization_pow_eq_self hn)
  have e := log_prod (s := n.primeFactors)
    (f := fun p => (p:ℝ) ^ n.factorization p) (fun p hp =>
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero))
  rw [z] at e
  simp only [Real.log_pow] at e
  exact e.symm

theorem fac_exp {p n : ℕ} (hp : p.Prime) (h : p ≤ n) :
    (n:ℝ) / p ≤ 2 * ((n.factorial.factorization p):ℝ) := by
  have hv : n/p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (Nat.lt_succ_of_lt (Nat.lt_succ_self (Nat.log p n)))]
    simpa only [pow_one] using
      (single_le_sum (f := fun i => n/p^i) (fun _ _ => Nat.zero_le _) (s := Ico 1 (Nat.log p n + 1 + 1))
        (mem_Ico.mpr (show 1 ≤ 1 ∧ 1 < Nat.log p n + 1 + 1 by omega)))
  have one := Nat.div_pos h hp.pos
  have h1 := Nat.lt_mul_div_succ n hp.pos
  have h2 := Nat.mul_le_mul_left p (show n/p+1 ≤ 2 * n.factorial.factorization p by omega)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp.pos),mul_comm]
  exact_mod_cast (h1.le.trans h2)

theorem prime_log (q : ℕ) (hq : 0 < q) (s : Finset ℕ)
    (pr : ∀ p ∈ s, p.Prime ∧ p ≤ q) : ∑ p ∈ s, log p / p ≤ 2 * log q := by
  have sub : s ⊆ q.factorial.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(pr p hp).1,
      Nat.dvd_factorial (pr p hp).1.pos (pr p hp).2, Nat.factorial_ne_zero _⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hq)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ s, 2 * ((q.factorial.factorization p:ℝ) * log p) := by
      refine sum_le_sum fun p h => ?_
      obtain ⟨hp,hpq⟩ := pr p h
      have z := mul_le_mul_of_nonneg_right (fac_exp hp hpq) (log_natCast_nonneg p)
      convert z using 1 <;> ring
    _ ≤ ∑ p ∈ q.factorial.primeFactors, 2 * ((q.factorial.factorization p:ℝ) * log p) :=
      sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by have := log_natCast_nonneg p; positivity)
    _ = 2 * log q.factorial := by rw [←mul_sum,log_sum _ (Nat.factorial_ne_zero _)]
    _ ≤ _ := by
      have z := log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos q))
        (show (q.factorial:ℝ) ≤ (q:ℝ)^q by exact_mod_cast Nat.factorial_le_pow q)
      rw [log_pow] at z
      linarith

/-- The contribution of all large prime reciprocals is arbitrarily small
on the log scale, uniformly in the set of primes being processed. -/
theorem prime_small {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∀ q : ℕ, 0 < q → ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ≤ q) →
      ∑ p ∈ s, (1:ℝ)/p ≤ (N:ℝ) + a * log q := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (2/a))
  refine ⟨N,fun q hq s pr => ?_⟩
  have est (p) (h : p ∈ s) :
      (1:ℝ)/p ≤ (if p < N then (1:ℝ) else 0) + a / 2 * (log p / p) := by
    have pp := (pr p h).1
    have hp := Nat.cast_pos (α := ℝ) |>.mpr pp.pos
    split
    · exact le_add_of_le_of_nonneg ((div_le_iff₀ hp).mpr
        (by rw [one_mul]; exact Nat.one_le_cast.mpr pp.pos)) (by have := log_natCast_nonneg p; positivity)
    next g =>
      have z := (lt_log_iff_exp_lt hp).mpr (hN.trans_le (Nat.cast_le.mpr (le_of_not_gt g)))
      rw [zero_add,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [(div_lt_iff₀ ha).mp z]) hp.le
  have first : ∑ p ∈ s, (if p < N then (1:ℝ) else 0) ≤ N := by
    simp only [sum_boole]
    exact Nat.cast_le.mpr ((card_le_card (show s.filter (· < N) ⊆ range N from
      fun i hi => mem_range.mpr (mem_filter.mp hi).2)).trans_eq (card_range _))
  refine (sum_le_sum est).trans ?_
  rw [sum_add_distrib,←mul_sum]
  linarith [mul_le_mul_of_nonneg_left (prime_log q hq s pr) ha.le]

#print axioms prime_small
#print axioms prime_log
end
end Protected
