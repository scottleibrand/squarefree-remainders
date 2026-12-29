import Rigidity.SeparationProof

/-! Comparison of true equal sums and separating flags.
The terminal charge also applies to flags obtained by a limit. -/
namespace Rigidity
open Finset Module
open scoped Classical
noncomputable section

def chargedEntropy {k r : ℕ} (F : EntropyFlag k r) (b : ℝ) : Prop :=
  0 ≤ b ∧ b < F.time (Fin.last r) ∧ separatesRows (F.V (Fin.last r)) ∧
  ∀ W, subflagTest F W → b * rankCost F W (Fin.last r) ≤ entropySurplus F W b

def entropyNecessity (k : ℕ) : Prop :=
  ∀ b c : ℝ, 0 < b → b < c → fgkGood k c →
    ∃ r : ℕ, ∃ F : EntropyFlag k r, chargedEntropy F b

structure LooseFlag (k r : ℕ) where
  V : Fin (r+1) → RowSpace k
  aboveDiagonal : ∀ i, diagonalLine k < V i
  growing : StrictMono V
  generated : ∀ i, Submodule.span ℚ (Set.range (@liftBits k) ∩ (V i : Set (Fin k → ℚ))) = V i
  time : Fin (r+1) → ℝ
  timeRange : ∀ i, time i ∈ Set.Ioc (0 : ℝ) 1
  descending : Antitone time
  law : Fin (r+1) → BitColumn k → ℝ
  nonneg : ∀ i x, 0 ≤ law i x
  total : ∀ i, ∑ x, law i x = 1
  supported : ∀ i x, liftBits x ∉ V i → law i x = 0

def approximateCharge {k r : ℕ} (F : LooseFlag k r) (b ε : ℝ) : Prop :=
  b ≤ F.time (Fin.last r) ∧ separatesRows (F.V (Fin.last r)) ∧
  ∀ W : Fin (r+1) → RowSpace k, Monotone W →
    (∀ i, diagonalLine k ≤ W i ∧ W i ≤ F.V i) →
    b * ((finrank ℚ (F.V (Fin.last r)) - finrank ℚ (W (Fin.last r)) : ℕ):ℝ) ≤
      (∑ i, (F.time i - if h : i.val < r then F.time ⟨i.val+1,by omega⟩ else b) *
        (partitionEntropy (F.law i) (fun x y => liftBits x - liftBits y ∈ W i) -
          ((finrank ℚ (F.V i) - finrank ℚ (W i) : ℕ):ℝ))) + ε

def looseNecessity (k : ℕ) : Prop :=
  ∀ b c : ℝ, 0 < b → b < c → fgkGood k c →
    ∀ ε : ℝ, 0 < ε → ∃ r : ℕ, r ≤ k ∧ ∃ F : LooseFlag k r, approximateCharge F b ε

end
end Rigidity
