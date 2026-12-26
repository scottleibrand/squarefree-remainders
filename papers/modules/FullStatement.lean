import SlopeStatement
import ScreenStatement

/-! Reliability for all odd inputs outside a power-saving exceptional
set. The condition is the boundedness of the finite reciprocal-order sums. -/
namespace FullStatement
open Finset Filter ShiftGap ShiftGap.Rankin PowerStatement JointStatement
open ScreenStatement ExceptionQuestion
open scoped Classical
noncomputable section

def finiteMass : Prop :=
  ∃ C : ℝ, ∀ s : Finset ℕ, ShiftGap.Envelope.Good s → ∑ p ∈ s, density p ≤ C

def tailBound (B : ℕ) (u : ℝ) :=
  ∀ s : Finset ℕ, ShiftGap.Envelope.Good s → (∀ p ∈ s, B < p) → ∑ p ∈ s, density p ≤ u

def bad (B : ℕ) (η : ℝ) (n : ℕ) :=
  Odd n ∧ ∃ k, 1 ≤ k ∧ k+2 ≤ H n ∧ (D k n = 0 ∨ ∃ Y ≥ B, ¬ approximate Y k n η)

def weak (B : ℕ) (η : ℝ) (n : ℕ) :=
  Odd n ∧ 3 ≤ H n ∧ η < truncated B 1 n - fraction 1 n

def full : Prop :=
  ∀ η : ℝ, 0 < η → ∃ B ≥ 2, atMost (Probe.total (bad B η)) (28/43)

def minimal : Prop :=
  ∃ B : ℕ, 2 ≤ B ∧ ∃ η : ℝ, η < 1 ∧ saving (Probe.total (weak B η))

def catastrophic : Prop :=
  ∀ B : ℕ, 2 ≤ B → ∀ η : ℝ, η < 1 →
    ∃ D b : ℕ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, n ≡ b [MOD D] →
      Odd n ∧ 3 ≤ H n ∧ truncated B 1 n = 1 ∧ fraction 1 n < 1-η

def nested : Prop :=
  ∀ d r : ℕ, 0 < d → Odd r → ∀ τ : ℝ, 0 < τ →
    ∃ D b : ℕ, 0 < D ∧ d ∣ D ∧ b ≡ r [MOD d] ∧
      ∀ᶠ n : ℕ in atTop, n ≡ b [MOD D] → Odd n ∧ 3 ≤ H n ∧ fraction 1 n < τ

def free (B y : ℕ) : Prop := ¬hitAbove B y

def conclusion : Prop :=
  (finiteMass ↔ full) ∧ (finiteMass ↔ minimal) ∧
    (¬finiteMass ↔ nested) ∧ (¬finiteMass ↔ catastrophic) ∧
    (0 < ShiftGap.Envelope.θ → full)

end
end FullStatement
