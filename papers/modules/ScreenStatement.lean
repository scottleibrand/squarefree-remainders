import JointStatement

/-! Truncating the full set of prime square divisors of the remainder.
The allowed approximation error and prime cutoff can change. The number
of positions reserved at each end is absolute. -/
namespace ScreenStatement
open Finset PowerStatement JointStatement LayerStatement
open scoped Classical
noncomputable section

abbrev Event := (ℕ → Prop) → Prop

def eligibleSets (k n : ℕ) :=
  (trials (H n) k n).filter fun s => ¬4 ∣ n - ∑ i ∈ s, (2:ℕ)^i

def hits (y p : ℕ) := p.Prime ∧ p^2 ∣ y
def hitAbove (B y : ℕ) := ∃ p > B, hits y p
def sampleRate (P : ℕ → Prop) (k n : ℕ) : ℝ :=
  (((eligibleSets k n).filter (fun s => P (n - ∑ i ∈ s, (2:ℕ)^i))).card:ℝ) / D k n

def truncated (B k n : ℕ) :=
  sampleRate (fun y => ∀ p ≤ B, ¬ hits y p) k n

def approximate (B k n : ℕ) (η : ℝ) :=
  sampleRate (hitAbove B) k n ≤ η ∧
  (∀ E : Event, |sampleRate (fun y => E (hits y)) k n -
    sampleRate (fun y => E (fun p => p ≤ B ∧ hits y p)) k n| ≤ η) ∧
  fraction k n ≤ truncated B k n ∧ truncated B k n ≤ fraction k n + η

def error (B₀ K : ℕ) (η : ℝ) (n : ℕ) :=
  ∃ k ≥ K, k+K ≤ H n ∧ (D k n = 0 ∨ ∃ B ≥ B₀, ¬approximate B k n η)

def comparison : Prop :=
  ∀ B k n : ℕ, ∀ E : Event,
    |sampleRate (fun y => E (hits y)) k n -
      sampleRate (fun y => E (fun p => p ≤ B ∧ hits y p)) k n| ≤ sampleRate (hitAbove B) k n

def conclusion : Prop :=
  comparison ∧ (∀ B k n, fraction k n ≤ truncated B k n) ∧
  ∃ K : ℕ, 2 < K ∧ ∀ η : ℝ, 0 < η → ∃ B₀ ≥ 2, few (error B₀ K η)

end
end ScreenStatement
