import BudgetStatement
import FullStatement
import RepresentationLimitQuestion

/-! Compare the finite budget on actual exponent sets with a full
period sampled independently in each coordinate. Equality is stated
for strict thresholds so it makes no assertion at an endpoint. -/
namespace PeriodBudget
open BudgetStatement
noncomputable section

def periodic (r : ℕ) (a : ℝ) : Prop :=
  ∀ B T n : ℕ, Representation.cycle B T → Odd n → a ≤ Representation.model B T r n

def agreement (r : ℕ) : Prop :=
  ∀ a : ℝ, criterion r a ↔ ∃ b : ℝ, a < b ∧ periodic r b

def conclusion : Prop :=
  (∀ r a, periodic r a ↔ ∀ n : ℕ, Odd n → a ≤ Representation.limitModel r n) ∧
  (∀ r, 1 ≤ r → ∀ a, floorAt r a → periodic r a) ∧
  (∀ r, 1 ≤ r → ∀ a, criterion r a → ∃ b, a < b ∧ periodic r b) ∧
  (FullStatement.finiteMass → ∀ r, 1 ≤ r → agreement r) ∧
  (∃ K : ℕ, 2 < K ∧ ∀ r ≥ K, agreement r) ∧
  agreement 1

end
end PeriodBudget
