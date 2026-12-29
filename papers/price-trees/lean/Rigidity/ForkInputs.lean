import Rigidity.PressLetters

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

open Real

/-- Resampling the root given the full vector below it. -/
def rootAttainment (k : ℕ) : Prop :=
  ∀ (L : SplitRows k), canonicalRows L → ∀ n : ℕ, ∀ i : Slot k, i.val < n →
    ∀ μ ∈ splitLaws L n, ∀ z : ℝ, ∃ ν ∈ splitLaws L n,
      (∀ S ⊆ pressDesc L i, partitionEntropy ν (pressLetters L S) =
        partitionEntropy μ (pressLetters L S)) ∧
      partitionEntropy ν (pressLetters L (pressBranch L i)) -
        partitionEntropy μ (pressLetters L (pressDesc L i)) +
        z * pressZero L (pressBranch L i) ν =
        log 2 * (pressZero L (pressChild L i false) μ + pressZero L (pressChild L i true) μ) -
        pressD z * pressZero L (pressDesc L i) μ

end
end Rigidity
