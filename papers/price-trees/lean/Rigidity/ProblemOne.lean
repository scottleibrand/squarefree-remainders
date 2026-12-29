import Rigidity.FGK

/-! Second presentation of Problem 1. Index the witnesses themselves
by Fin k and impose both endpoints explicitly, even for arbitrary A. -/
namespace Rigidity
open Filter
open scoped Topology
noncomputable section

def indexedEvent (k : ℕ) (c D : ℝ) (A : Finset ℕ) : Prop :=
  ∃ (U : Fin k → Finset ℕ) (s : ℕ), Function.Injective U ∧
    ∀ j, (∀ n ∈ U j, n ∈ A ∧ D ^ c ≤ (n:ℝ) ∧ (n:ℝ) ≤ D) ∧ ∑ n ∈ U j, n = s

def indexedBeta (k : ℕ) : ℝ :=
  sSup {c : ℝ | c < 1 ∧ Tendsto (fun D : ℝ => logProb D (indexedEvent k c D)) atTop (𝓝 1)}

end
end Rigidity
