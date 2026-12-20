import RepresentationQuestion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! A single limiting function for each sufficiently large k. The
approximation by finite models is uniform in odd n and in such k.
All counts are of ordered representations with positive exponents. -/
namespace Representation
open Real
noncomputable section

def limitModel (k n : ℕ) : ℝ :=
  sInf {x | ∃ B T, cycle B T ∧ model B T k n = x}

def refinedClaim : Prop :=
  ∃ K : ℕ, 0 < K ∧
    (∀ η : ℝ, 0 < η → ∃ D : ℕ, ∀ B ≥ D, ∀ T, cycle B T →
      ∀ k ≥ K, ∀ n : ℕ, Odd n → |model B T k n - limitModel k n| ≤ η) ∧
    (∀ k ≥ K, ∀ η : ℝ, 0 < η →
      negligible (fun n => Odd n ∧ η < |actual k n - limitModel k n|))

def constantClaim : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℕ, 0 < K ∧ ∀ k ≥ K,
    (∀ n : ℕ, Odd n → |limitModel k n - 8/π^2| ≤ η) ∧
    negligible (fun n => Odd n ∧ η < |actual k n - 8/π^2|)

end
end Representation
