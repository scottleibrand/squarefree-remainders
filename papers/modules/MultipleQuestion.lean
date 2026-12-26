import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Log

/-! Only Mathlib is imported. The summands are distinct positive
powers and a positive squarefree remainder. Lists are in decreasing
order, so permutations cannot inflate the count. -/
namespace MultipleQuestion
open Finset
open scoped Classical
noncomputable section

def value (w : List ℕ) := (w.map (fun i => 2^i)).sum
def valid (k n : ℕ) (w : List ℕ) : Prop :=
  w.length = k ∧ w.Pairwise (· > ·) ∧ (∀ e ∈ w, 0 < e) ∧
    value w < n ∧ Squarefree (n - value w)

/-- At least c times floor(log₂ n) to the d representations. -/
def rich (k d : ℕ) (c : ℝ) (n : ℕ) : Prop :=
  ∃ W : Finset (List ℕ), c*(Nat.log 2 n:ℝ)^d ≤ (W.card:ℝ) ∧ ∀ w ∈ W, valid k n w

def rate (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X →
    (((Ioc 0 X).filter P).card:ℝ) ≤ C*(X:ℝ)^((423:ℝ)/709+ε)

/-- A fixed, possibly very large threshold. No unproved number-theoretic
hypothesis occurs here. The original question with k = 1 is open. -/
def claim : Prop := ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
  ∃ c : ℝ, 0 < c ∧ rate (fun n => Odd n ∧ ¬rich k k c n)

end
end MultipleQuestion
