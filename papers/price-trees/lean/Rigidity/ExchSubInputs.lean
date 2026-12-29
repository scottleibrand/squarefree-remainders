import Rigidity.LowerOrderInputs
import Rigidity.PressGradient

namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {μ : BitColumn k → ℝ} {v w : Slot k}

def exchBoth (L : SplitRows k) (B : SplitSet k) (v : Slot k) (x : BitColumn k) : Prop :=
  childFree L B v false x ∧ childFree L B v true x

def exchMerge (L : SplitRows k) (B : SplitSet k) (v : Slot k) (x : BitColumn k) : Prop :=
  exchBoth L B v x ∧ splitLetter L v x = 0

def exchBranchPay (L : SplitRows k) (B : SplitSet k) (v : Slot k)
    (z : BitColumn k → ℝ) (x : BitColumn k) : ℝ :=
  log 2 * (freeCount (childFree L B v false x) + freeCount (childFree L B v true x)) -
    (if exchBoth L B v x then pressD (z x) else 0)

def exchOneStep : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ {L : SplitRows k}, canonicalRows L →
  ∀ {τ : Equiv.Perm (Slot k)}, (∀ i j, splitAncestor L i j → τ i < τ j) →
  ∀ {A B : SplitSet k}, lowerIdeal L A → B ⊆ A → (∀ i ∈ B, ∀ j ∈ A, τ i < τ j → j ∈ B) →
  ∀ {v}, v ∈ B → (∀ i ∈ B, τ v ≤ τ i) →
  ∀ z : BitColumn k → ℝ, (∀ x y, pressLetters L (B.erase v) x y → z x = z y) →
  ∀ μ ∈ probVectors (BitColumn k),
    (retainedScore L τ μ B v + ∑ x, μ x * (if exchMerge L B v x then z x else 0) ≤
      ∑ x, μ x * exchBranchPay L B v z x) ∧
    ∃ ν ∈ probVectors (BitColumn k),
      (∀ g : BitColumn k → ℝ, (∀ x y, pressLetters L (B.erase v) x y → g x = g y) →
        ∑ x, ν x * g x = ∑ x, μ x * g x) ∧
      (∀ u ∈ B.erase v, retainedScore L τ ν B u = retainedScore L τ μ (B.erase v) u) ∧
      retainedScore L τ ν B v + ∑ x, ν x * (if exchMerge L B v x then z x else 0) =
        ∑ x, μ x * exchBranchPay L B v z x

end
end Rigidity
