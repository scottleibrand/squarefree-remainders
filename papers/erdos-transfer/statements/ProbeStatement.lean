import FibreQuestion
import PowerStatement

/-! Compare the original one-power problem (exponent zero allowed)
with simultaneous success using distinct *positive* exponents.
A counts the odd inputs failing at any one exact number of summands. -/
namespace ProbeStatement
open PowerStatement ExceptionQuestion Finset
open scoped Classical
noncomputable section

def fails (n : ℕ) : Prop := Odd n ∧ ∃ k : ℕ, 1 ≤ k ∧ k+2 ≤ H n ∧ U k n = 0
def A (X : ℕ) : ℝ := ((Icc 1 X).filter fails).card

def comparison : Prop :=
  ∃ G : ℝ, 0 < G ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    E X ≤ A X + 1 ∧ A X ≤ G * E X + C * (X:ℝ)^(28/43+ε)

def conclusion : Prop :=
  comparison ∧
  (∀ β : ℝ, 28/43 < β → (bound E β ↔ bound A β)) ∧
  (∀ β : ℝ, 28/43 ≤ β → (atMost E β ↔ atMost A β)) ∧
  (saving E ↔ saving A)

end
end ProbeStatement
