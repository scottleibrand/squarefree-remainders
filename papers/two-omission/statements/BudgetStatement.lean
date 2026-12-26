import RosterStatement
import SlopeStatement
import SwapBinary

/-! A finite optimization on the actual first h exponents. A budget
exponent may depend on the requested positive slack. -/
namespace BudgetStatement
open Finset Filter BinaryLayer PowerStatement JointStatement ExceptionQuestion
open RosterStatement (weight)
open ShiftGap.Envelope (Good)
open scoped Classical
noncomputable section

def safe (P : Finset ℕ) (b : ℕ) (s : Finset ℕ) :=
  ∀ p ∈ P, ¬value s ≡ b [MOD p^2]

def score (P : Finset ℕ) (b h r : ℕ) : ℝ :=
  (((layer h r).filter (safe P b)).card:ℝ) / h.choose r

def legalScore (P : Finset ℕ) (k n : ℕ) : ℝ :=
  (((viable (H n) k n).filter (safe P n)).card:ℝ) / (D k n:ℝ)

def floorAt (r : ℕ) (a : ℝ) :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ h : ℕ in atTop, ∀ P, Good P →
    weight P ≤ ((2:ℝ)^h)^γ → ∀ b, a ≤ score P b h r

def left (r : ℕ) (a : ℝ) (n : ℕ) :=
  Odd n ∧ 2*r+1 ≤ H n ∧ fraction r n < a

def right (r : ℕ) (a : ℝ) (n : ℕ) :=
  Odd n ∧ 2*r+1 ≤ H n ∧ fraction (H n-(r+1)) n < a

def interval (r : ℕ) (a : ℝ) (n : ℕ) :=
  Odd n ∧ ∃ k, r ≤ k ∧ k+(r+1) ≤ H n ∧ fraction k n < a

def works (E : ℝ → ℕ → Prop) (a : ℝ) := ∃ b : ℝ, a < b ∧ saving (Probe.total (E b))

def criterion (r : ℕ) (a : ℝ) := ∃ b : ℝ, a < b ∧ floorAt r b

def conclusion : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ a : ℝ,
    (criterion r a ↔ works (left r) a) ∧
    (criterion r a ↔ works (right r) a) ∧
    (criterion r a ↔ works (interval r) a)

end
end BudgetStatement
