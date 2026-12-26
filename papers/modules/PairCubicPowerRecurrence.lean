import PairCubicPowerFactor

/-! Newton's identities in the sign convention used by the additive
character generating polynomial. This is a finite recurrence proof. -/
namespace PairLfun
open Finset
variable {A S : ℕ → ℂ}

def Recurs (A S : ℕ → ℂ) :=
  ∀ n : ℕ, 0 < n → (n:ℂ)*A n = ∑ d ∈ Icc 1 n, S d * A (n-d)

private theorem tail (one : A 0 = 1) (cut : ∀ n, 4 ≤ n → A n = 0) (h : Recurs A S)
    (k : ℕ) :
    0 = S (k+1)*A 3 + S (k+2)*A 2 + S (k+3)*A 1 + S (k+4) := by
  have e := h (k+4) (by omega)
  have z : (∑ d ∈ Icc 1 k, S d * A (k+4-d)) = 0 := by
    apply sum_eq_zero
    intro d hd
    rw [cut _ (by have := (mem_Icc.mp hd).2;omega),mul_zero]
  rw [cut _ (by omega),mul_zero,
      sum_Icc_succ_top (a:=1) (b:=k+3) (by omega),
      sum_Icc_succ_top (a:=1) (b:=k+2) (by omega),
      sum_Icc_succ_top (a:=1) (b:=k+1) (by omega),
      sum_Icc_succ_top (a:=1) (b:=k) (by omega),z,zero_add,
      show k+4-(k+1)=3 by omega,show k+4-(k+2)=2 by omega,
      show k+4-(k+3)=1 by omega,Nat.sub_self,one,mul_one] at e
  exact e

theorem power_identity (one : A 0 = 1) (cut : ∀ n, 4 ≤ n → A n = 0) (h : Recurs A S) :
    ∃ a b c : ℂ, ∀ n : ℕ, 0 < n → S n = -(a^n+b^n+c^n) := by
  obtain ⟨a,b,c,e1,e2,e3⟩ := reciprocal_roots (A 1) (A 2) (A 3)
  have s1 : S 1 = -(a+b+c) := by simpa [one,e1] using (h 1 (by decide)).symm
  have s2 : S 2 = -(a^2+b^2+c^2) := by
    have e := h 2 (by decide)
    rw [sum_Icc_succ_top (a:=1) (b:=1) (by decide)] at e
    norm_num [one,e1,e2,s1] at e
    linear_combination -e
  have s3 : S 3 = -(a^3+b^3+c^3) := by
    have e := h 3 (by decide)
    rw [sum_Icc_succ_top (a:=1) (b:=2) (by decide),
      sum_Icc_succ_top (a:=1) (b:=1) (by decide)] at e
    norm_num [one,e1,e2,e3,s1,s2] at e
    linear_combination -e
  refine ⟨a,b,c,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro np
    match n with
    | 0 => omega
    | 1 => simpa only [pow_one] using s1
    | 2 => exact s2
    | 3 => exact s3
    | k+4 =>
      have e := tail one cut h k
      rw [e1,e2,e3,ih (k+1) (by omega) (by omega),ih (k+2) (by omega) (by omega),
        ih (k+3) (by omega) (by omega)] at e
      linear_combination -e

#print axioms power_identity
end PairLfun
