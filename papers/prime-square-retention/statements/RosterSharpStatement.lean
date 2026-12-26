import WeightedRosterStatement

/-! A logarithmic power at the finite budget scale. Empirical tests
may repeat the same shift. Their prime-square labels are observed once,
then evaluated at all indices with their multiplicities. -/
namespace RosterSharpStatement
open Finset Filter TowellStatement
open RosterStatement (weight)
open WeightedRosterStatement (probability exceptions)
open scoped Classical
noncomputable section
universe u

def fail (P : Finset ℕ) {m : ℕ} (g : Fin m → ℕ) (τ M : ℝ) (s : Labels) :=
  ∀ A ⊆ P, weight A ≤ M →
    τ < ∑ i : Fin m, if ∃ p ∈ P, p ∉ A ∧ (p, g i) ∈ s then (1:ℝ)/m else 0

def trial (P : Finset ℕ) {m : ℕ} (g : Fin m → ℕ) (τ M : ℝ) (s : Labels) : ℝ :=
  if fail P g τ M s then 1 else 0

def modelBound (r : ℕ) (τ : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) →
    ∀ m : ℕ, 0 < m → ∀ g : Fin m → ℕ, ∀ M : ℝ, 1 ≤ M →
      model P (univ.image g) (trial P g τ M) ≤ C * (1+Real.log M)^(r-1) / M

def conclusion : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (ι : Type u) (I : Finset ι) (w : ι → ℝ) (f : ι → ℕ), probability I w →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) → ∀ M : ℝ, 1 ≤ M → M ≤ X →
        ((exceptions X I w f P η M).card:ℝ) ≤
          C*((X:ℝ)*(1+Real.log M)^(⌊1/η⌋₊-1)/M + (X:ℝ)^(28/43+ε))

end
end RosterSharpStatement
