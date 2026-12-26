import PrimeLawStatement

/-! A consequence for using a table of small divisibility tests.
The same error tolerance suffices for every partition at a cutoff,
including the multiplier for squarefree counts. This is an asymptotic
statement. The comparison with an unadjusted constant at finite heights
is entirely experimental. -/
namespace CorrectionStatement
open Finset Real PowerStatement JointStatement ScreenStatement PrimeLawStatement
open scoped Classical
noncomputable section

def low (B : ℕ) (E : Event) : Event := fun x => E fun p => p ≤ B ∧ x p
def high (B : ℕ) (F : Event) : Event := fun x => F fun p => B < p ∧ x p
def joint (B : ℕ) (E F : Event) : Event := fun x => low B E x ∧ high B F x
def factor (B : ℕ) := (8/π^2)/retain B

def splitLaw (μ : Event → ℝ) :=
  ∀ B : ℕ, ∀ E F : Event, μ (low B E) = model B E ∧
    μ (joint B E F) = model B E * μ (high B F)

def calibration (μ : Event → ℝ) :=
  ∀ η : ℝ, ∀ k n : ℕ, (∀ E : Event, |rate E k n - μ E| ≤ η) →
    ∀ B : ℕ, ∀ E F : Event,
      |rate (joint B E F) k n - rate (low B E) k n * μ (high B F)| ≤ η

def succeeds (η : ℝ) (B k n : ℕ) :=
  |fraction k n - factor B * truncated B k n| ≤ η ∧
  |(truncated B k n - fraction k n) - (retain B - 8/π^2)| ≤ η ∧
  |sampleRate (hitAbove B) k n - (1-factor B)| ≤ η

def estimates : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℕ, 2 < K ∧
    few (fun n => ∃ k ≥ K, k+K ≤ H n ∧ (D k n = 0 ∨ ∃ B, ¬succeeds η B k n))

def conclusion : Prop :=
  estimates ∧ ∃ μ : Event → ℝ, optimal μ ∧ typical μ ∧ splitLaw μ ∧ calibration μ

end
end CorrectionStatement
