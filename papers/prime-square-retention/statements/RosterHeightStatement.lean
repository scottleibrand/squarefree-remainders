import RosterMarkerStatement

/-! At the exact reciprocal tolerance 1/r, the worst cost for
weighted lists interpolates between two scales. For X at least
the cube of the budget both estimates have the same form. -/
namespace RosterHeightStatement
open Finset Filter Real WeightedRosterStatement
open scoped Classical
noncomputable section
universe u

def size (r X : ℕ) (M : ℝ) :=
  (X:ℝ)*(1+log M)^(r-2)*min (1+log M) (1+log (1+log X))/M

def maximumBound (r X : ℕ) (M C : ℝ) :=
  ∀ (ι : Type u) (I : Finset ι) (w : ι → ℝ) (f : ι → ℕ), probability I w →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) →
    ((exceptions X I w f P (1/(r:ℝ)) M).card:ℝ) ≤ C

def upper : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ M : ℝ, 1 ≤ M → M ≤ X → maximumBound.{u} r X M
        (C*(size r X M + (X:ℝ)^(28/43+ε)))

def sharp : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ M : ℕ in atTop,
    ∀ X : ℕ, M^3 ≤ X →
      maximumBound.{u} r X M (C*size r X M) ∧
      ∃ (I : Finset (ℕ ⊕ ℕ)) (w : ℕ ⊕ ℕ → ℝ) (f : ℕ ⊕ ℕ → ℕ) (P : Finset ℕ),
        probability I w ∧ (∀ p ∈ P, p.Prime ∧ 2 < p) ∧
        c*size r X M ≤ ((exceptions X I w f P (1/(r:ℝ)) M).card:ℝ)

def conclusion : Prop := upper.{u} ∧ sharp.{u}

end
end RosterHeightStatement
