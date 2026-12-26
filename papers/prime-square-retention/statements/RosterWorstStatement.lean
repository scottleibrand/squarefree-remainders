import RosterShortStatement

/-! The actual exception count for the first k shifts controls *all*
list sizes uniformly for polynomial heights at least M³. The same
example works over the entire half-open interval of tolerances. -/
namespace RosterWorstStatement
open Finset Filter RosterStatement TowellAllStatement Real
open scoped Classical
noncomputable section

def cost (X k : ℕ) (η M : ℝ) : ℝ :=
  (exceptions X (pool X) (range k) η M).card

def size (X k : ℕ) (M : ℝ) : ℝ :=
  (X:ℝ)*(1+log M)^(k-1)/M

def conclusion : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ D : ℝ, 0 ≤ D → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ M : ℕ in atTop,
    ∀ X : ℕ, M^3 ≤ X → log X ≤ D*log M →
    ∀ η : ℝ, 1/((k:ℝ)+1) ≤ η → η < 1/(k:ℝ) →
      c*size X k M ≤ cost X k η M ∧ cost X k η M ≤ C*size X k M ∧
      ∀ P S : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) →
        ((exceptions X P S η M).card:ℝ) ≤ cost X k η M + C*(X:ℝ)^(28/43+ε) ∧
        ((exceptions X P S η M).card:ℝ) ≤ (1+ζ)*cost X k η M ∧
        (k+2 ≤ S.card → ((exceptions X P S η M).card:ℝ) ≤ ζ*X/M)

end
end RosterWorstStatement
