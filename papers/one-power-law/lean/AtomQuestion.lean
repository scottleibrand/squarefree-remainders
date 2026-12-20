import RepresentationQuestion
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace LocalLaw
open Finset Representation
open scoped Classical
noncomputable section

/-! Frequency of success fractions near a given point. The normalization
is by all inputs, although we count only odd ones. To give an atom means
that arbitrarily narrow windows retain a fixed positive upper density. -/

def weight (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then (orderOf (2 : ZMod (p^2)) : ℝ)/(p:ℝ)^2 else 0

def mass (z : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ 0 < X ∧
    c*X ≤ (((Ioc 0 X).filter fun n => Odd n ∧ |actual 1 n - z| ≤ η).card : ℝ)

def dichotomy : Prop :=
  ((∃ z : ℝ, 0 < z ∧ mass z) ↔ Summable weight) ∧ (mass 1 ↔ Summable weight)

end
end LocalLaw
