import Rigidity.CreditInputs

/-! Direct route, tree-transfer.tex, Correction on fresh integers.
The old row differences have to be realized by actual pairs of fresh
integers. No probability for an equal-sums event is an input. -/
namespace Rigidity
open Finset Filter
open scoped Classical
noncomputable section

/-- Edges connect the two representatives at a split. The right subtree
indicator changes at that edge alone. -/
structure SplitRows (k : ℕ) where
  left : Fin (k-1) → Fin k
  right : Fin (k-1) → Fin k
  bit : Fin k → Fin (k-1) → Bool
  distinct : Function.Injective bit
  first : ∀ i, bit (left i) i = false
  second : ∀ i, bit (right i) i = true
  off : ∀ i j, j ≠ i → bit (left i) j = bit (right i) j
  connected : ∀ f : Fin k → ℕ, (∀ i, f (left i) = f (right i)) → ∀ u v, f u = f v

/-- z(i,true) goes to the right subtree, z(i,false) to its complement. -/
def balances {k : ℕ} (L : SplitRows k) (B R : Finset ℕ) : Prop :=
  ∃ (U : Fin k → Finset ℕ) (z : Fin (k-1) × Bool → ℕ),
    (∀ u, U u ⊆ B) ∧ Function.Injective z ∧ R = univ.image z ∧
    ∀ i, (∑ n ∈ U (L.left i), n) + z (i,false) =
      (∑ n ∈ U (L.right i), n) + z (i,true)

/-- A lower bound by counting distinct patterns, after observing only B.
The good observations and the fresh window may vary between steps. -/
def patternStep {k : ℕ} (L : SplitRows k) (ρ δ D : ℝ) (S T : Finset ℕ) : Prop :=
  ∃ (W : Finset ℕ) (G : Finset ℕ → Prop), Disjoint S W ∧ W ⊆ T ∧
    logProb D (fun A => ¬ G (A ∩ S)) ≤ δ ∧
    ∀ B ⊆ S, G B → ∃ (P : Finset (Finset ℕ)) (w : ℝ), P ⊆ W.powerset ∧
      0 < w ∧ ρ ≤ P.card * w ∧ ∀ R ∈ P, w ≤ atomWeight W R ∧ balances L B R

def pairSchedule (k : ℕ) (b : ℝ) : Prop :=
  ∃ L : SplitRows k, ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ J : ℕ, ∀ᶠ D : ℝ in atTop, ∃ S : ℕ → Finset ℕ, Monotone S ∧
      (∀ j, S j ⊆ (ambient D).filter fun n => D ^ b < (n : ℝ)) ∧
      ∀ j < J, patternStep L ρ δ D (S j) (S (j+1))

def cutPatterns : Prop :=
  ∀ (B : ℝ) (T : BinaryTree), rootCut B T → pairSchedule (leafCount T) (freezeRatio * B)

end
end Rigidity
