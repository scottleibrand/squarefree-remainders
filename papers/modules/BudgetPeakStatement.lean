import BudgetStatement
import BufferStatement

/-! The sharp guarantee as a function of the number reserved.
A statement at the critical fraction itself is deliberately absent. -/
namespace BudgetPeakStatement
open Finset Filter Real PowerStatement JointStatement ExceptionQuestion BudgetStatement
open ShiftGap.Envelope (θ)
open scoped Classical Topology
noncomputable section

def β (r : ℕ) : ℝ := sSup {b | floorAt r b}

def threshold (r : ℕ) (E : ℝ → ℕ → Prop) : Prop :=
  (∀ a : ℝ, a < β r → saving (Probe.total (E a))) ∧
  (∀ a : ℝ, β r < a → ¬saving (Probe.total (E a)))

def precise : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    (∀ a : ℝ, criterion r a ↔ a < β r) ∧
    threshold r (BudgetStatement.left r) ∧
    threshold r (BudgetStatement.right r) ∧
    threshold r (BudgetStatement.interval r)

def growth : Prop :=
  β 1 = θ ∧
  (∀ r k : ℕ, 1 ≤ r → r ≤ k → β r ≤ β k) ∧
  (∀ r : ℕ, 1 ≤ r → 0 ≤ β r ∧ β r ≤ 8/π^2 - BufferStatement.gap r) ∧
  Tendsto β atTop (𝓝 (8/π^2))

def onset : Prop :=
  ∃ R : ℕ, 1 ≤ R ∧ (R = 1 ↔ 0 < θ) ∧
    (∀ r : ℕ, 1 ≤ r → (0 < β r ↔ R ≤ r))

def conclusion : Prop := precise ∧ growth ∧ onset

end
end BudgetPeakStatement
