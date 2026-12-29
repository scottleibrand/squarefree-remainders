import Rigidity.Wiring
import Rigidity.QuotientChain
import Rigidity.ProfileInputs

/-! Structural inputs for simultaneous realization. No cumulative
inequality, stage average, subflag test or probability limit is assumed. -/
namespace Rigidity
noncomputable section

/-- One sample space for the whole stage at a given instant. All active
coordinates must be projected from the SAME random bit column. -/
structure CutAssembly {k r : ℕ} (F : EntropyFlag k r) (B : ℝ) where
  last : freezeRatio*B < F.time (Fin.last r)
  first : F.time 0 < 1
  top : F.V (Fin.last r) = ⊤
  D : (Fin k → ℚ) →ₗ[ℚ] (ℕ → ℚ)
  ker : D.ker ≤ diagonalLine k
  n : Fin (r+1) → ℕ
  bound : ∀ j, n j ≤ k-1
  pad : ∀ j x, x ∈ F.V j → ∀ d, n j ≤ d → D x d = 0
  full : ∀ j i, i < n j → ¬ lacksPivot ((F.V j).map D) i
  start : Fin (k-1) → Fin (r+1)
  active : ∀ i j, start i ≤ j ↔ i.val < n j
  path : Fin (k-1) → List Bool
  context : Fin (k-1) → List Bool
  six : ∀ i, (context i).length = 6
  atPath : ∀ i, F.time (start i) = blockTime blockScale (path i ++ context i)
  cutoff : ∀ i, B ≤ F.time (start i)
  wiring : ∀ (j : Fin (r+1)) t, stageEnd F (freezeRatio*B) (j.val+1) < t → t ≤ F.time j →
    Nonempty (BlockWiring (F.V j) D (n j)
      (fun i => if h : i < k-1 then path ⟨i,h⟩ ++ context ⟨i,h⟩ else []) (max B t))

def cutAssemblies : Prop :=
  ∀ (B : ℝ) (T : BinaryTree), rootCut B T →
    ∃ (r : ℕ) (F : EntropyFlag (leafCount T) r), Nonempty (CutAssembly F B)
end
end Rigidity
