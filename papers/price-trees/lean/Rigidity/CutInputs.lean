import Rigidity.CutTree
import Rigidity.Separation

/-! The two outstanding inputs are separate propositions. Neither is
asserted. The analytical transfer is required only for fixed finite flags.
The input can be replaced by a proof specific to the constructed trees. -/
namespace Rigidity

def cutFlags : Prop :=
  ∀ (B : ℝ) (T : BinaryTree), rootCut B T →
    ∃ (r : ℕ) (F : EntropyFlag (leafCount T) r), fullStrictEntropy F (freezeRatio * B)

def fullStrictTransfer : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (r : ℕ) (F : EntropyFlag k r) (b : ℝ),
    fullStrictEntropy F b → treeGood k b

end Rigidity
