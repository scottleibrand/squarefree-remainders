import SquareMobius

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section
namespace DivisorMean

theorem sqMu_convolve (f : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (sqMu*f) (p^k) = f (p^k) - if 2 ≤ k then f (p^(k-2)) else 0 := by
  rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => sqMu a * f b),
    Nat.divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk,sqMu_prime_pow hp,sub_mul,ite_mul,one_mul,
    zero_mul,sum_sub_distrib,sum_ite_eq',mem_range,Nat.zero_lt_succ,ite_true,pow_zero,
    Nat.div_one]
  by_cases h : 2 ≤ k
  · simp [h,Nat.pow_div h hp.pos]
  simp [h]

theorem tau_apply (n : ℕ) : (Z*Z) n = (n.divisors.card : ℝ) := by
  rw [coe_zeta_mul_apply]
  have ht : ∀ i ∈ n.divisors, Z i = 1 :=
    fun i hi => zon (Nat.pos_of_mem_divisors hi).ne'
  exact (sum_congr rfl ht).trans (by simp)

lemma z_prime (f : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (Z*f) (p^k) = ∑ i ∈ range (k+1), f (p^i) := by
  rw [coe_zeta_mul_apply, Nat.divisors_prime_pow hp, sum_map]
  rfl

lemma twice_prime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (Z*Z) (p^k) = (k : ℝ)+1 := by
  rw [tau_apply,Nat.divisors_prime_pow hp,card_map,card_range]
  norm_cast

lemma thrice_prime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (Z*(Z*Z)) (p^k) = ((k : ℝ)+1)*(k+2)/2 := by
  rw [z_prime _ hp]
  simp_rw [twice_prime hp]
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem four_prime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    four (p^k) = ((k : ℝ)+1)*(k+2)*(k+3)/6 := by
  rw [four,z_prime _ hp]
  simp_rw [thrice_prime hp]
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

/-- Pointwise square on the left, Dirichlet convolution on the right. -/
theorem tau_square_conv : (Z*Z).pmul (Z*Z) = sqMu * four := by
  have hz : Z.IsMultiplicative := isMultiplicative_zeta.natCast
  have h2 := hz.mul hz
  have h4 : four.IsMultiplicative := hz.mul (hz.mul h2)
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (h2.pmul h2)
    _ (sqMu_mult.mul h4)).mpr
  intro p k hp
  rw [pmul_apply,twice_prime hp,sqMu_convolve _ hp,four_prime hp]
  by_cases hk : 2 ≤ k
  · rw [ite_eq_left hk,four_prime hp,Nat.cast_sub hk]
    push_cast
    ring
  interval_cases k <;> norm_num

theorem tau_square_apply (n : ℕ) :
    (n.divisors.card : ℝ)^2 = (sqMu * four) n := by
  rw [← tau_square_conv,pmul_apply,tau_apply,sq]

#print axioms sqMu_convolve
#print axioms four_prime
#print axioms tau_square_conv
#print axioms tau_square_apply

end DivisorMean
