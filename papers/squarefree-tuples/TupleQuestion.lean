import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Squarefree

/-! The question in mathlib vocabulary, independent of the proof. -/
namespace SquarefreePatterns
open Finset Filter
open scoped Classical

/-- Uniform error term for r-tuples of squarefree shifts in intervals.
Here 1 ≤ b unless H is empty. N may be zero. The infimum is the limit
of the nonincreasing sequence of finite local density products. -/
def claim : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ M : ℕ, 0 < M ∧ ∃ γ : ℝ, 1 < γ ∧
  ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
  ∀ (H : Finset ℕ) (b N : ℕ),
  (∀ h ∈ H, h^M ≤ X) → (H.card:ℝ) ≤ D*(Nat.log 2 X:ℝ)^γ →
  (∀ h ∈ H, h < b) → b+N ≤ X+1 → N ≤ X →
  |(((range N).filter fun i => ∀ h ∈ H, Squarefree (b+i-h)).card:ℝ) -
    N * (⨅ T : ℕ, ∏ p ∈ (Icc 2 T).filter Nat.Prime,
      (1 - ((H.image fun h => h%(p^2)).card:ℝ)/(p:ℝ)^2))| ≤
    C*(X:ℝ)^(423/709+ε)

end SquarefreePatterns
