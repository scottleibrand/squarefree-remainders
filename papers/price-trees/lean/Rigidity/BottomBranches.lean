import Rigidity.ConvMove
import Rigidity.ConvAtomBounds

/-! Atom comparisons used to identify the law of an optimal branch. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

def branchChecks (k : ℕ) : Prop :=
  ∀ (L : SplitRows k), canonicalRows L → ∀ p ∈ conePrices L, (∀ j, 0 < p j) →
  ∀ (i : Fin k) (τ : Equiv.Perm (Slot k)), (∀ a b, p a < p b → τ a < τ b) →
  ∀ q ∈ splitLaws L i.val, priceEval p (splitGradient L i.val τ q) = splitPressure L i.val p →
  ∀ A, legalSplits L i A → ∀ v ∈ A, ∀ x, 0 < q x →
    let f := childFree L A v false x
    let g := childFree L A v true x
    let r := retainedAtoms L τ q A v x
    ((f ∨ g) → r 0 ≤ r 1 + r 2 ∧ r 1 ≤ r 0 ∧ r 2 ≤ r 0) ∧
    (f ∧ g → r 1 = r 2) ∧
    (¬f → ∀ y, keptHistory L τ A v x y → x (L.left v) = y (L.left v)) ∧
    (¬g → ∀ y, keptHistory L τ A v x y → x (L.right v) = y (L.right v))

end
end Rigidity
