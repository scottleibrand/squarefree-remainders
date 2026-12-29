import FinalGrid
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

theorem ProofGrid.hooley (g : ProofGrid) :
    ∃ c : ℝ, 0.425 < c ∧
    ∀ w : ℝ, 0 < w → Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (⨆ a : ℝ, (↑(n.divisors.filter fun d : ℕ =>
          Real.log d ∈ Set.Ioc a (a + w)).card : ℝ)) ^ 2) /
            (x * Real.log x)) atTop (𝓝 (w ^ 2 * c)) :=
  ⟨_,g.lower,Hooley.distribution.2.2⟩

#print axioms ProofGrid.hooley
end Peaks
