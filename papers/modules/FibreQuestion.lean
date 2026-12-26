import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat

/-! Standalone statements of the prime and squarefree tests for Erdős problem 11.
Every counting function has an integer argument and counts the positive integers up to it. -/
namespace ExceptionQuestion
open Finset Real
open scoped Classical
noncomputable section

def exceptional (n : ℕ) := Odd n ∧ ¬∃ e : ℕ, 2^e < n ∧ Squarefree (n-2^e)

def E (X : ℕ) : ℝ := ((Icc 1 X).filter exceptional).card

def restricted (S : ℕ → Prop) (c X : ℕ) : ℝ :=
  ((Icc 1 X).filter fun n => S n ∧ n ≡ c [MOD 36] ∧ exceptional n).card

def bound (f : ℕ → ℝ) (β : ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → f X ≤ C*(X:ℝ)^β
def saving (f : ℕ → ℝ) := ∃ β : ℝ, β < 1 ∧ bound f β
def atMost (f : ℕ → ℝ) (β : ℝ) := ∀ γ : ℝ, β < γ → bound f γ

def test (S : ℕ → Prop) (b : ℝ) := ∀ c : ℕ, c.Coprime 36 →
  (saving E ↔ saving (restricted S c)) ∧
  (∀ β : ℝ, b ≤ β → (atMost E β ↔ atMost (restricted S c) β))

def piAP (X q a : ℕ) : ℝ :=
  ((Icc 1 X).filter fun n => n.Prime ∧ n ≡ a [MOD q]).card

/-- Maynard, On the Brun–Titchmarsh theorem, Theorem 3, only at X = 2^L.
The inequality has been multiplied by the positive denominator. -/
def primeInput := ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 2 ≤ Q ∧ ∃ C : ℝ, 0 < C ∧
  ∀ L q a : ℕ, Q ≤ q → q^8 ≤ 2^L → 0 < a → a < q → a.Coprime q →
    (2:ℝ)^L ≤ C*(q:ℝ)^ε*q.totient*log ((2:ℝ)^L)*piAP (2^L) q a

def squarefreeTest := test Squarefree (2/3)
def primeTest := primeInput → test Nat.Prime (15/16)

def consequence := primeInput →
  (∃ B : ℕ, ∀ p : ℕ, B ≤ p → p.Prime → p ≡ 7 [MOD 36] →
    ∃ e : ℕ, 2^e < p ∧ Squarefree (p-2^e)) → saving E

/-- The part of Xylouris, Bonn dissertation, Lemma 6.2(a,b), used here.
The real endpoint is allowed to depend on the residue as well as the modulus. -/
def xylouris := ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 2 ≤ Q ∧ ∃ C : ℝ, 0 < C ∧
  ∀ q a : ℕ, Q ≤ q → 0 < a → a < q → a.Coprime q →
    ∃ x : ℝ, (q:ℝ)^(211/50:ℝ) ≤ x ∧ x ≤ (q:ℝ)^5 ∧
      x^(1-ε) ≤ C * q.totient * log x * piAP ⌊x⌋₊ q a

def variableTest := xylouris → ∀ c : ℕ, c.Coprime 36 → ∀ β : ℝ, β < 1 →
  atMost (restricted Nat.Prime c) β → atMost E (max (9/10) (1-211/250*(1-β)))

def ninety := xylouris →
  (∃ B : ℕ, ∀ p : ℕ, B ≤ p → p.Prime → p ≡ 7 [MOD 36] →
    ∃ e : ℕ, 2^e < p ∧ Squarefree (p-2^e)) → atMost E (9/10)

end
end ExceptionQuestion
