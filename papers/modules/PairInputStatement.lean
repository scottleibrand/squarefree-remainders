import TowellStatement

/-! A positive two-prime counting input and a comparison of labelled
observations. No cancellation is permitted in the counting hypothesis.
Each represented n is counted once, even if it admits multiple pairs. -/
namespace PairInput
open Finset Filter Real TowellStatement
open scoped Classical
noncomputable section

def represented (β : ℝ) (X a b n : ℕ) : Prop :=
  n ≤ X ∧ a < n ∧ b < n ∧ ∃ q r : ℕ,
    q.Prime ∧ r.Prime ∧ q < r ∧ (r:ℝ) ≤ (X:ℝ)^(1-β) ∧ (X:ℝ)^β < (q:ℝ)*r ∧
    q^2 ∣ n-a ∧ r^2 ∣ n-b

def Positive (β : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ a b : ℕ, a ≠ b → ∀ S : Finset ℕ,
    (∀ n ∈ S, represented β X a b n) → (S.card:ℝ) ≤ C*(X:ℝ)^(β+δ)

def Labelled (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ, 1 < γ ∧
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (P H : Finset ℕ) (b N : ℕ) (F : Score),
      (∀ p ∈ P, p.Prime ∧ 2 < p) → (H.card:ℝ) ≤ D*(Nat.log 2 X:ℝ)^γ →
      Odd b → (∀ h ∈ H, h < b) → b+2*N ≤ X+2 → (∀ s, |F s| ≤ 1) →
      |sample P H b N F - N * model P H F| ≤ C*(X:ℝ)^(β+ε)

end
end PairInput
