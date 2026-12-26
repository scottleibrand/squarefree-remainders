import PairInputStatement

/-! Positive dyadic boxes. Larger root u has multiplier h.
A pair admitting several multipliers still contributes only once.
The sign convention is t = h u² − j v². -/
namespace PairBox
open Finset Filter Real
open scoped Classical
noncomputable section

def valid (X U V : ℕ) (t : ℤ) (u v : ℕ) :=
  u.Prime ∧ v.Prime ∧ v < u ∧ U < u ∧ u ≤ 2*U ∧ V < v ∧ v ≤ 2*V ∧
    (¬ u ∣ t.natAbs) ∧ (¬ v ∣ t.natAbs) ∧
    ∃ h j : ℕ, h ∈ Icc 1 (X/U^2) ∧ j ∈ Icc 1 (X/V^2) ∧
      (u:ℤ)^2*h-(v:ℤ)^2*j=t

def bound (β : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ U V : ℕ, 0 < V → V ≤ U → (X:ℝ)^β < 4*U*V → (U:ℝ) ≤ (X:ℝ)^(1-β) →
    ∀ t : ℤ, t ≠ 0 → t.natAbs ≤ X → ∀ S : Finset (ℕ × ℕ),
      (∀ p ∈ S, valid X U V t p.1 p.2) → (S.card:ℝ) ≤ C*(X:ℝ)^(β+δ)

def small (β : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ U V : ℕ, 0 < V → V ≤ U → (X:ℝ)^β < 4*U*V → (U:ℝ) ≤ (X:ℝ)^(1-β) →
    (V:ℝ) ≤ (X:ℝ)^(β-3/10) →
    ∀ t : ℤ, t ≠ 0 → t.natAbs ≤ X → ∀ S : Finset (ℕ × ℕ),
      (∀ p ∈ S, valid X U V t p.1 p.2) → (S.card:ℝ) ≤ C*(X:ℝ)^(β+δ)

def large (β : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ U V : ℕ, 0 < V → V ≤ U → (X:ℝ)^β < 4*U*V → (U:ℝ) ≤ (X:ℝ)^(1-β) →
    (X:ℝ)^(β-3/10) < (V:ℝ) →
    ∀ t : ℤ, t ≠ 0 → t.natAbs ≤ X → ∀ S : Finset (ℕ × ℕ),
      (∀ p ∈ S, valid X U V t p.1 p.2) → (S.card:ℝ) ≤ C*(X:ℝ)^(β+δ)

end
end PairBox
