import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Elementary uniform estimates for nonnegative multiplicative functions
bounded by the squared divisor function on prime powers. -/
noncomputable section
open Real Finset ArithmeticFunction
namespace DeltaOrder

structure Admissible (f : ArithmeticFunction ℝ) : Prop where
  nn : ∀ n, 0 ≤ f n
  mult : f.IsMultiplicative
  pp : ∀ p : ℕ, p.Prime → ∀ k : ℕ, f (p^k) ≤ ((k:ℝ)+1)^2

/-- Explicit tails at the smallest possible prime. -/
private def U (k : ℕ) : ℝ :=
  (2*(k:ℝ)^2 + 16*k + 36) / 2^k
private def V (k : ℕ) : ℝ :=
  (2*(k:ℝ)^3 + 16*(k:ℝ)^2 + 54*k + 80) / 2^k

lemma quadratic_sum (x : ℕ) :
    ∑ k ∈ range x, ((k:ℝ)+3)^2 / 2^k ≤ 36 := by
  have eq (k : ℕ) : ((k:ℝ)+3)^2/2^k = U k - U (k+1) := by
    unfold U
    rw [pow_succ]
    push_cast
    field_simp
    ring
  simp_rw [eq]
  rw [sum_range_sub']
  have : 0 ≤ U x := by unfold U; positivity
  linarith [show U 0 = 36 by norm_num [U]]

lemma cubic_sum (x : ℕ) :
    ∑ k ∈ range x, ((k:ℝ)+1)*((k:ℝ)+2)^2 / 2^k ≤ 80 := by
  have eq (k : ℕ) : ((k:ℝ)+1)*((k:ℝ)+2)^2/2^k = V k - V (k+1) := by
    unfold V
    rw [pow_succ]
    push_cast
    field_simp
    ring
  simp_rw [eq]
  rw [sum_range_sub']
  have : 0 ≤ V x := by unfold V; positivity
  linarith [show V 0 = 80 by norm_num [V]]

variable {f : ArithmeticFunction ℝ}

def localTerm (f : ArithmeticFunction ℝ) (p k : ℕ) := f (p ^ k) / (p:ℝ)^k

lemma local_nn (hf : Admissible f) (p k : ℕ) : 0 ≤ localTerm f p k :=
  div_nonneg (hf.nn _) (by positivity)

lemma local_upper (hf : Admissible f) {p : ℕ} (hp : Nat.Prime p) (x : ℕ) :
    (∑ k ∈ range (x+2), localTerm f p k) ≤
      exp (f p / (p:ℝ) + 36*((p:ℝ)⁻¹)^2) := by
  have e (k : ℕ) : localTerm f p (k+1+1) ≤
      (((k:ℝ)+3)^2 / 2^k) * ((p:ℝ)⁻¹)^2 := by
    unfold localTerm
    have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₂ k
    calc
      _ ≤ ((↑(k+1+1:ℕ):ℝ)+1)^2 / (p:ℝ)^(k+1+1) :=
        div_le_div_of_nonneg_right (hf.pp p hp _) (by positivity)
      _ = (((k:ℝ)+3)^2 / (p:ℝ)^k) * ((p:ℝ)⁻¹)^2 := by
        rw [pow_succ,pow_succ]
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hpow) (sq_nonneg _)
  rw [sum_range_succ',sum_range_succ']
  have h := sum_le_sum (s:=range x) (fun k _ => e k)
  rw [← sum_mul] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right (quadratic_sum x) (sq_nonneg _))
  have h₀ : localTerm f p 0 = 1 := by simp [localTerm,hf.mult.1]
  have h₁ : localTerm f p (0+1) = f p / (p:ℝ) := by simp [localTerm]
  rw [h₀,h₁]
  exact le_trans (by linarith) (add_one_le_exp _)

#print axioms local_upper
#print axioms cubic_sum
end DeltaOrder
