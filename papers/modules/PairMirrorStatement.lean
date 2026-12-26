import PairSieveStatement

/-! Large prime squares on opposite sides of a decomposition m=n+(m−n).
In hit the smaller prime belongs to the first summand. Both permits
either ordering and counts each n only once. -/
namespace PairMirror
open Finset Filter

def hit (X m n : ℕ) :=
  0 < n ∧ n < m ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧
    (r:ℝ) ≤ (X:ℝ)^(3/8:ℝ) ∧ (X:ℝ)^(5/8:ℝ) < (q:ℝ)*r ∧
    q^2 ∣ n ∧ r^2 ∣ m-n

def Positive : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ m : ℕ, m ≤ X → ∀ S : Finset ℕ, (∀ n ∈ S, hit X m n) →
      (S.card:ℝ) ≤ C*(X:ℝ)^(5/8+δ)

def Both : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ m : ℕ, m ≤ X → ∀ S : Finset ℕ,
      (∀ n ∈ S, 0<n ∧ n<m ∧ (hit X m n ∨ hit X m (m-n))) →
      (S.card:ℝ) ≤ C*(X:ℝ)^(5/8+δ)

end PairMirror
