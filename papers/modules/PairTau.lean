import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity

/-! A soft uniform bound for signed levels. For a fixed L and all sufficiently
large R, every positive integer ≤ R^L has at most R positive divisors. -/
namespace PairBound
open Finset Filter

lemma exponent_cost (m : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ e : ℕ, (e+1)^m ≤ C*2^e := by
  have bound := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) m
    (by norm_num : (1:ℝ) < 2)).bound (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp bound
  let C := (N+1)^m
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,fun e => ?_⟩
  by_cases h : e+1 ≤ N
  · exact le_trans (Nat.pow_le_pow_left (by omega : e+1 ≤ N+1) m)
      (Nat.le_mul_of_pos_right C (by positivity))
  have t := hN (e+1) (by omega)
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ (↑(e+1:ℕ):ℝ)^m),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^(e+1))] at t
  rw [pow_succ] at t
  have b : ((↑(e+1:ℕ):ℝ)^m) ≤ 2^e := by linarith
  exact le_trans (by exact_mod_cast b : (e+1)^m ≤ 2^e) (Nat.le_mul_of_pos_left _ cp)

lemma divisor_cost (m : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, n ≠ 0 → n.divisors.card ^ m ≤ C*n := by
  obtain ⟨C,cp,h⟩ := exponent_cost m
  refine ⟨C^(2^m),fun n hn => ?_⟩
  let F (p : ℕ) := if p < 2^m then C else 1
  have cost (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1)^m ≤ F p * p^(n.factorization p) := by
    let e := n.factorization p
    by_cases b : p < 2^m
    · rw [show F p = C by simp [F,b]]
      exact (h e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.prime_of_mem_primeFactors hp).two_le _))
    rw [show F p = 1 by simp [F,b],one_mul]
    calc
      _ ≤ (2^e)^m := Nat.pow_le_pow_left Nat.lt_two_pow_self m
      _ = (2^m)^e := by rw [← pow_mul,← pow_mul,Nat.mul_comm e]
      _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt b) e
  have small : ∏ p ∈ n.primeFactors, F p ≤ C^(2^m) := by
    have sub : n.primeFactors.filter (fun p => p < 2^m) ⊆ range (2^m) :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    have c := card_le_card sub
    rw [card_range] at c
    unfold F
    rw [← prod_filter,prod_const]
    exact Nat.pow_le_pow_right cp c
  rw [Nat.card_divisors hn,← prod_pow]
  have q := prod_le_prod₀ (fun p _ => Nat.zero_le ((n.factorization p+1)^m)) cost
  rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn] at q
  exact q.trans (Nat.mul_le_mul_right _ small)

def tauCap (M R : ℕ) := ∀ n : ℕ, n ≠ 0 → n ≤ M → n.divisors.card ≤ R

theorem divisor_cap (L : ℕ) : ∀ᶠ R : ℕ in atTop, tauCap (R^L) R := by
  obtain ⟨C,h⟩ := divisor_cost (L+1)
  filter_upwards [eventually_ge_atTop C] with R hR
  intro n hn hi
  have t : n.divisors.card ^ (L+1) ≤ R^(L+1) := by
    rw [pow_succ' R]
    exact (h n hn).trans (Nat.mul_le_mul hR hi)
  by_contra! e
  exact (not_le.mpr (Nat.pow_lt_pow_left e (by omega : L+1 ≠ 0))) t

end PairBound
