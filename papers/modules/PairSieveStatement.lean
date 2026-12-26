import PairBoxStatement
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.Real.Sqrt

/-! Interfaces for the positive square sieve. The tent is intentionally
unnormalized, counting every pair of representatives in its range.
The set W may be any subset of the good prime factors of h. -/
namespace PairSieve
open Finset
open scoped Classical
noncomputable section

def quad (p : ℕ) (x : ℤ) : ℝ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    ((quadraticChar (ZMod p) x : ℤ) : ℝ)
  else 0

def weight (h : ℕ) (t v j : ℤ) : Prop :=
  v.natAbs.Coprime h ∧ (h:ℤ) ∣ j*v^2+t

def term (h p q : ℕ) (t v j : ℤ) : ℝ :=
  if weight h t v j then quad p (j*v^2+t)*quad q (j*v^2+t) else 0

def Good (h : ℕ) (W : Finset ℕ) (t : ℤ) : Prop :=
  ∀ ℓ ∈ W, ℓ.Prime ∧ 3 < ℓ ∧ ℓ ∣ h ∧ ¬ℓ^2 ∣ h ∧ ¬ℓ ∣ t.natAbs

def core (W : Finset ℕ) : ℕ := ∏ ℓ ∈ W, ℓ

def Aux (h p : ℕ) (t : ℤ) : Prop :=
  p.Prime ∧ 2 < p ∧ ¬p ∣ h ∧ ¬p ∣ t.natAbs

def tent (h p q : ℕ) (t : ℤ) (L K : ℕ) : ℝ :=
  ∑ a ∈ range L, ∑ b ∈ range L, ∑ c ∈ range K, ∑ d ∈ range K,
    term h p q t ((a:ℤ)-b) ((c:ℤ)-d)

def Completion : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (h p q : ℕ) (t : ℤ) (W : Finset ℕ) (L K : ℕ),
    0 < h → t ≠ 0 → Good h W t → Aux h p t → Aux h q t → p ≠ q → 0 < L → 0 < K →
      |tent h p q t L K| ≤ (L:ℝ)*K * (A*3^W.card*(core W).divisors.card) *
        ((L:ℝ)*K/((h:ℝ)*p*q) + ((h:ℝ)*p*q + L + K)/Real.sqrt (core W))

end
end PairSieve
