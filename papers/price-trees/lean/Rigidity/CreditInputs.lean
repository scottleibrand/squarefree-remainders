import Rigidity.CutInputs

/-! Two finer inputs for the direct route of tree-transfer.tex. -/
namespace Rigidity
open Filter Finset
open scoped Classical
noncomputable section

def reserve {r : ℕ} (b : ℝ) (j : Fin (r+1)) : ℝ := if j = Fin.last r then b else 0

/-- Stage-averaged form of (prefix), (end), (chain). -/
def coordinateTests {k r : ℕ} (F : EntropyFlag k r) (b : ℝ) : Prop :=
  0 < b ∧ b < F.time (Fin.last r) ∧ F.time 0 < 1 ∧ F.V (Fin.last r) = ⊤ ∧
  ∃ (a : Fin (k-1) → Fin (r+1)) (h : Fin (k-1) → Fin (r+1) → ℝ),
    (∀ i q, a i ≤ q → 0 < ∑ j : Fin (r+1), if a i ≤ j ∧ j ≤ q
       then stageLength F b j * (h i j - 1) - reserve b j else 0) ∧
    ∀ W, subflagTest F W →
      ∃ m : Fin (k-1) → Fin (r+1) → Prop,
        (∀ i j, m i j → a i ≤ j) ∧
        (∀ i j l, a i ≤ j → j ≤ l → m i l → m i j) ∧
        (∀ j, (∑ i, if m i j then (1:ℝ) else 0) = rankCost F W j) ∧
        (∀ j, (∑ i, if m i j then h i j else 0) ≤ cosetEntropy F W j)

def cutCredits : Prop :=
  ∀ (B : ℝ) (T : BinaryTree), rootCut B T →
    ∃ (r : ℕ) (F : EntropyFlag (leafCount T) r), coordinateTests F (freezeRatio * B)

/-- Failure after opening eligible cells indexed by a deterministic mask. -/
def miss (k : ℕ) (b D : ℝ) (S A : Finset ℕ) : Prop := ¬ treeEvent k b D (A ∩ S)

/-- The same positive probability must work for all fixed J. D may depend on J. -/
def finiteRescue (k : ℕ) (b : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ J : ℕ, ∀ᶠ D : ℝ in atTop, ∃ S : ℕ → Finset ℕ, Monotone S ∧
      ∀ j < J, ∃ G : Finset ℕ → Prop, logProb D (fun A => ¬ G A) ≤ δ ∧
        ρ * logProb D (fun A => miss k b D (S j) A ∧ G A) ≤
          logProb D (fun A => miss k b D (S j) A ∧ ¬ miss k b D (S (j+1)) A)

def rescueFromCredits : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (r : ℕ) (F : EntropyFlag k r) (b : ℝ),
    coordinateTests F b → finiteRescue k b
end
end Rigidity
