import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Standalone statement, independent of the machinery of the proof. -/
open Filter Topology
namespace Hooley

/-- The second moment of the largest number of divisors in a logarithmic interval
of fixed positive width. The same coefficient works for every width. -/
def statement : Prop :=
  ∃ c : ℝ, 3 / (Real.pi ^ 2 * (3/2 - Real.log 2)) ≤ c ∧ 0 < c ∧
    ∀ w : ℝ, 0 < w → Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (⨆ a : ℝ, (↑(n.divisors.filter fun d : ℕ =>
          Real.log d ∈ Set.Ioc a (a + w)).card : ℝ)) ^ 2) /
            (x * Real.log x)) atTop (𝓝 (w ^ 2 * c))

end Hooley
