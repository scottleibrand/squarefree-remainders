import RosterSharpStatement

/-! Uniform upper and lower scales at every tolerance. The lower
example may use a very large input range compared with the budget. -/
namespace RosterOptimalStatement
open Finset Filter RosterStatement
open scoped Classical
noncomputable section
universe u

def size (η : ℝ) (X : ℕ) (M : ℝ) :=
  (X:ℝ)*(1+Real.log M)^(⌊1/η⌋₊-1)/M

def upper : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ P S : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) →
      ∀ M : ℝ, 1 ≤ M → M ≤ X →
        ((exceptions X P S η M).card:ℝ) ≤ C*(size η X M + (X:ℝ)^(28/43+ε))

def lower : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ M : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      1 ≤ M ∧ M ≤ X ∧ ∃ P S : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p) ∧
        c*size η X M ≤ ((exceptions X P S η M).card:ℝ)

def conclusion : Prop := RosterSharpStatement.conclusion.{u} ∧ upper ∧ lower

end
end RosterOptimalStatement
