import DeltaLocal
import Reduction

/-! The actual Fourier pair numerator is an admissible arithmetic
function, with exactly the prime values in the separation lemma. -/
noncomputable section
open Real Finset DeltaLimit
namespace DeltaOrder

private def character (l u : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else phase (-log n*l) u,by simp⟩

private lemma char_mult (l u : ℝ) : (character l u).IsMultiplicative := by
  constructor
  · simp [character, phase, wave]
  intro m n _
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  simp only [character,ArithmeticFunction.coe_mk,ite_eq_right hm,ite_eq_right hn,ite_eq_right (mul_ne_zero hm hn),
    Nat.cast_mul,log_mul (by exact_mod_cast hm : (m:ℝ) ≠ 0) (by exact_mod_cast hn : (n:ℝ) ≠ 0),
    phase,wave,← Complex.exp_add]
  congr 1
  push_cast
  ring

def transform (l u : ℝ) := character l u * (↑ArithmeticFunction.zeta : ArithmeticFunction ℂ)

lemma transform_mult (l u : ℝ) : (transform l u).IsMultiplicative :=
  (char_mult l u).mul ArithmeticFunction.isMultiplicative_zeta.natCast

lemma transform_eq (n : ℕ) (l u : ℝ) :
    transform l u n = ∑ i ∈ n.divisors, phase (-log i * l) u := by
  rw [transform,ArithmeticFunction.coe_mul_zeta_apply]
  refine sum_congr rfl fun i hi => ?_
  simp only [character,ArithmeticFunction.coe_mk,ite_eq_right (Nat.pos_of_mem_divisors hi).ne']

lemma transform_norm (n : ℕ) (l u : ℝ) : ‖transform l u n‖ ≤ tau n := by
  rw [transform_eq]
  refine (norm_sum_le _ _).trans ?_
  simp only [phase,wave_one,sum_const,nsmul_eq_mul,mul_one,tau,le_refl]

def pairFn (l u v : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => ‖transform l u n‖ * ‖transform l v n‖,by simp⟩

lemma pair_eq {n : ℕ} (hn : n ≠ 0) (l u v : ℝ) :
    weight (fun _ => 1) n * (‖phi n l u‖ * ‖phi n l v‖) = pairFn l u v n := by
  have h := tau_pos hn
  simp only [weight,one_mul,phi,pairFn,ArithmeticFunction.coe_mk,transform_eq,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr h.le)]
  field_simp
  simp only [mul_comm]

theorem admissible_pair (l u v : ℝ) : Admissible (pairFn l u v) := by
  have h := transform_mult l
  constructor
  · intro n
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · constructor
    · simp only [pairFn,ArithmeticFunction.coe_mk,(h u).1,(h v).1,norm_one,mul_one]
    · intro m n hmn
      simp only [pairFn,ArithmeticFunction.coe_mk,(h u).2 hmn,(h v).2 hmn,norm_mul]
      ring
  intro p hp k
  have ht : tau (p^k) = (k:ℝ)+1 := by
    simp [tau,Nat.divisors_prime_pow hp]
  rw [← ht,sq]
  exact mul_le_mul (transform_norm _ _ _) (transform_norm _ _ _) (norm_nonneg _)
    (by unfold tau; positivity)

private lemma prime_transform {p : ℕ} (hp : p.Prime) (x : ℕ) (u : ℝ) :
    ‖transform (log x)⁻¹ u p‖ = primeAmp (angle x p * |u|) := by
  rw [transform_eq,hp.divisors,sum_insert (by simp [hp.ne_one.symm]),sum_singleton]
  have h : phase (-log 1 * (log x)⁻¹) u = 1 := by simp [phase,wave]
  rw [Nat.cast_one,h,phase,show 2*π*u*(-log p*(log x)⁻¹) = -(angle x p*u) by unfold angle; ring]
  change primeAmp _ = _
  have h₁ : 0 ≤ primeAmp (-(angle x p*u)) := norm_nonneg _
  have h₂ : 0 ≤ primeAmp (angle x p * |u|) := norm_nonneg _
  suffices primeAmp (-(angle x p*u)) ^ 2 = primeAmp (angle x p * |u|) ^ 2 by
    nlinarith
  rw [amp_sq,amp_sq,cos_neg]
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu]
  rw [abs_of_nonpos hu,mul_neg,cos_neg]

lemma prime_pair {p : ℕ} (hp : p.Prime) (x : ℕ) (u v : ℝ) :
    pairFn (log x)⁻¹ u v p = primeAmp (angle x p * |u|) * primeAmp (angle x p * |v|) :=
  congrArg₂ (· * ·) (prime_transform hp x u) (prime_transform hp x v)

#print axioms admissible_pair
#print axioms prime_pair
end DeltaOrder
