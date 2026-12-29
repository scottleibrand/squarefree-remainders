import Rigidity.LowerOrderInputs
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

structure LowerFixed {k r : ℕ} (P : LowerPlan k r) (σ : Equiv.Perm (Slot k)) : Prop where
  order : ∀ v w, splitAncestor P.L v w → σ v < σ w
  sorted : ∀ i j, P.p i < P.p j → σ i < σ j
  pos : ∀ v, 0 < P.p v
  cone : ∀ v w, splitAncestor P.L v w → 7/5 * P.p v ≤ P.p w
  edge : ∀ v w, directSplit P.L v w → P.p w ≤ 50 * P.p v
  score : ∀ i v, v ∈ P.A i →
    P.g i v ≤ partitionEntropy (P.q i)
      (lowerRefine (keptHistory P.L σ (P.A i) v) (letterCode P.L v)) -
      partitionEntropy (P.q i) (keptHistory P.L σ (P.A i) v)

def lowerOrderAtScale (z : ℝ) : Prop :=
  ∀ {N B : ℝ}, 0 < B → 2000*B ≤ N →
    ∃ (k r : ℕ) (P : LowerPlan k r) (σ : Equiv.Perm (Slot k)), 2 ≤ k ∧
      (1/(2000*B))^z * N^z ≤ k ∧ B ≤ N*P.b ∧ LowerFixed P σ


end
end Rigidity
