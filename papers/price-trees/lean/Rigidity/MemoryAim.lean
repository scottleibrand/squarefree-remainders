import Rigidity.MemoryChecks

namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

def memoryGrowth (n : ℕ) (d : ℝ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∃ k : ℕ, 2 ≤ k ∧ R^d ≤ (k:ℝ) ∧
    ∃ (L : SplitRows k) (p : Prices k) (τ : Equiv.Perm (Slot k)),
      canonicalRows L ∧ MemoryChecks L p τ n ∧ ∑ i, p i ≤ (k:ℝ)*R

def memoryBound : Prop :=
  ∀ {z d : ℝ} {n : ℕ}, limitingExponent z → 16 ≤ n → 0 < d →
    memoryGrowth n d → d/(1+d)/(1+42*memoryE n) ≤ z

def memoryRelaxedGrowth (n : ℕ) (d : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∃ k : ℕ, 2 ≤ k ∧ R^d ≤ (k:ℝ) ∧
    ∃ (L : SplitRows k) (p : Prices k),
      canonicalRows L ∧ lowerCone L p ∧ memorySuper L p (memoryE n) ∧ ∑ i, p i ≤ C*(k:ℝ)*R

def memoryRelaxedBound : Prop :=
  ∀ {z d : ℝ} {n : ℕ}, limitingExponent z → 16 ≤ n → 0 < d →
    memoryRelaxedGrowth n d → d/(1+d)/(1+42*memoryE n) ≤ z

end
end Rigidity
