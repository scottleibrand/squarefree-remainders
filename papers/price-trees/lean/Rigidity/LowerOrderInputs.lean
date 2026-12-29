import Rigidity.LowerQuantProof
import Rigidity.LowerQuantInfo
import Rigidity.PositivePrices
import Rigidity.RowClock

/-! Prices are unnormalised. Active sets are independent of chronology. -/
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

def lowerIdeal (L : SplitRows k) (A : SplitSet k) :=
  ∀ v w, splitAncestor L v w → w ∈ A → v ∈ A

def lowerCone (L : SplitRows k) (p : Prices k) :=
  (∀ v, 0 < p v) ∧ ∀ v w, splitAncestor L v w → 7/5*p v ≤ p w

def lowerPress (L : SplitRows k) (A : SplitSet k) (p : Prices k) :=
  sSup {z | ∃ (τ : Equiv.Perm (Slot k)) (μ : BitColumn k → ℝ),
    μ ∈ probVectors (BitColumn k) ∧ z = priceEval p (retainedScore L τ μ A)}

def lowerSurplus (L : SplitRows k) (A : SplitSet k) (p : Prices k) :=
  lowerPress L A p - ∑ v ∈ A, p v

def lowerOrderMax : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ {L : SplitRows k}, canonicalRows L →
    ∀ {p : Prices k}, lowerCone L p → ∀ {A : SplitSet k}, lowerIdeal L A →
    ∀ {π : Equiv.Perm (Slot k)}, (∀ i j, p i < p j → π i < π j) →
    ∃ q ∈ probVectors (BitColumn k), (∀ x, ¬ supportedBits L A x → q x = 0) ∧
      lowerPress L A p = priceEval p (retainedScore L π q A) ∧
      ∀ B ⊆ A, lowerIdeal L B → ∀ v ∈ B, ∀ x, 0 < q x →
        branchLaw (childFree L B v false x) (childFree L B v true x)
          (retainedAtoms L π q B v x)

def lowerSubmod : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ {L : SplitRows k}, canonicalRows L →
    ∀ {p : Prices k}, lowerCone L p → ∀ {A : SplitSet k}, lowerIdeal L A →
    ∀ {v w}, v ≠ w → v ∉ A → w ∉ A → lowerIdeal L (insert v A) → lowerIdeal L (insert w A) →
      lowerPress L A p + lowerPress L (insert v (insert w A)) p ≤
        lowerPress L (insert v A) p + lowerPress L (insert w A) p

end
end Rigidity
