import Rigidity.Models
import Rigidity.Separation

namespace Rigidity
open Real Filter
open scoped Topology
noncomputable section

/-- Projection of a weak flag, E (br:fixed-rate). -/
def restrictRule : Prop :=
  ∀ j k : ℕ, 2 ≤ j → 2 ≤ k →
    separationThreshold ((j-1)*(k-1)+1) ≤ separationThreshold j * separationThreshold k

/-- The common exponent is finite. The real limit is also included. -/
def limitingExponent (z : ℝ) : Prop :=
  0 < z ∧ endpointExponent = ↑z ∧ zetaPlus = ↑z ∧ zetaMinus = ↑z ∧
    Tendsto (fun k : ℕ => log k / log (1 / beta k)) atTop (𝓝 z)

/-- The four bounds at every multiplicity, with the same real exponent. -/
def fixedRate (z : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (1/100:ℝ) * ((k:ℝ)-1)^(-1/z) ≤ beta k ∧ beta k ≤ (k:ℝ)^(-1/z) ∧
    ((k:ℝ)-1)^(-1/z) ≤ separationThreshold k ∧ separationThreshold k ≤ 100 * (k:ℝ)^(-1/z)

/-- Choose fixed parameters before sending the size of any of the three
models to infinity. We state a strict inequality to leave iteration room. -/
def geometricChoice (z : ℝ) : Prop :=
  ∀ γ : ℝ, z < γ → ∃ k : ℕ, 2 ≤ k ∧ ∃ a : ℝ,
    separationThreshold k < a ∧ a < 1 ∧ ((k:ℝ)-1) * a^γ < 1

end
end Rigidity
