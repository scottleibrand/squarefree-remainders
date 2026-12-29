import Rigidity.DepthFields
import Rigidity.CreditInputs
/-! Realization obligations for the finite table. No strict test, exponent
claim, probability limit, or assumption on a cumulative prefix appears here. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section

def stageEnd {k r : ℕ} (F : EntropyFlag k r) (b : ℝ) (j : ℕ) : ℝ :=
  if hj : j ≤ r then F.time ⟨j, by omega⟩ else b

def profileModel {k r : ℕ} (F : EntropyFlag k r) (B : ℝ) : Prop :=
  let b := freezeRatio * B
  b < F.time (Fin.last r) ∧ F.time 0 < 1 ∧ F.V (Fin.last r) = ⊤ ∧
  ∃ (a : Fin (k-1) → Fin (r+1)) (g : Fin (k-1) → Fin 64)
      (h : Fin (k-1) → Fin (r+1) → ℝ),
    (∀ i, B ≤ F.time (a i)) ∧
    (∀ i j, a i ≤ j →
      let A := frozenArea (g i).val (F.time (a i)) B
      A (stageEnd F b (j.val+1)) - A (F.time j) ≤ stageLength F b j * h i j) ∧
    ∀ W, subflagTest F W →
      ∃ m : Fin (k-1) → Fin (r+1) → Prop,
        (∀ i j, m i j → a i ≤ j) ∧
        (∀ i j l, a i ≤ j → j ≤ l → m i l → m i j) ∧
        (∀ j, (∑ i, if m i j then (1:ℝ) else 0) = rankCost F W j) ∧
        (∀ j, (∑ i, if m i j then h i j else 0) ≤ cosetEntropy F W j)

def cutProfiles : Prop :=
  ∀ (B : ℝ) (T : BinaryTree), rootCut B T →
    ∃ (r : ℕ) (F : EntropyFlag (leafCount T) r), profileModel F B

end
end Rigidity
