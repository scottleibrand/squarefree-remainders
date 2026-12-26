import CoverFraction
import JointStatement
import ProbeSumBase

/-! The same sharp success threshold for a single summand and for all
prescribed counts simultaneously. Fractions are among legal subtractions.
The two strict inequalities deliberately leave equality open. -/
namespace SlopeStatement
open ShiftGap.Envelope PowerStatement JointStatement Filter
open scoped Classical
noncomputable section

def deficit (a : ℝ) (n : ℕ) :=
  Odd n ∧ ∃ k : ℕ, 1 ≤ k ∧ k+2 ≤ H n ∧ JointStatement.fraction k n < a

def single (a : ℝ) (n : ℕ) :=
  Odd n ∧ 3 ≤ H n ∧ JointStatement.fraction 1 n < a

def conclusion : Prop :=
  0 ≤ θ ∧ θ ≤ 47/60 ∧
  (∀ a : ℝ, a < θ → ExceptionQuestion.atMost (Probe.total (deficit a)) (28/43)) ∧
  (∀ a : ℝ, θ < a →
    (∃ D b : ℕ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, n ≡ b [MOD D] → single a n) ∧
    ¬ExceptionQuestion.saving (Probe.total (single a)) ∧
    ¬ExceptionQuestion.saving (Probe.total (deficit a))) ∧
  (0 < θ ↔ ∃ a : ℝ, 0 < a ∧ ExceptionQuestion.saving (Probe.total (deficit a)))

end
end SlopeStatement
