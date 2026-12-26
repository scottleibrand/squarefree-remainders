import TowellAllStatement
import Mathlib.Data.Int.ModEq

/-! Integer shifts with their original labels. Inputs are b, b+2, ...,
b+2*N-2 with b odd. Each input and each difference n-h lies in [1,X].
No parity condition on h is imposed. The finite and all-prime comparisons
hold with the same constant. -/
namespace TowellSignedStatement
open TowellAllStatement (pool)
open Finset Filter
open scoped Classical Topology
noncomputable section

abbrev Labels := Finset (ℕ × ℤ)
abbrev Score := Labels → ℝ

def observed (P : Finset ℕ) (H : Finset ℤ) (n : ℕ) : Labels :=
  (P ×ˢ H).filter fun x => x.2 ≡ (n:ℤ) [ZMOD ↑(x.1^2:ℕ)]

def row (H : Finset ℤ) (p t : ℕ) : Labels := observed {p} H t

def model (P : Finset ℕ) (H : Finset ℤ) (F : Score) : ℝ :=
  if hp : P.Nonempty then
    let p := P.max' hp
    (∑ t ∈ range (p^2), model (P.erase p) H (fun s => F (s ∪ row H p t))) / (p:ℝ)^2
  else F ∅
termination_by P.card
decreasing_by exact card_erase_lt_of_mem (max'_mem P hp)

def prediction (H : Finset ℤ) (F : Score) (T : ℕ) := model (pool T) H F
def expectation (H : Finset ℤ) (F : Score) := limUnder atTop (prediction H F)
def sample (P : Finset ℕ) (H : Finset ℤ) (b N : ℕ) (F : Score) :=
  ∑ i ∈ range N, F (observed P H (b+2*i))

def allowed (X n : ℕ) (H : Finset ℤ) :=
  ∀ h ∈ H, 1 ≤ (n:ℤ)-h ∧ (n:ℤ)-h ≤ X

def complete : Prop :=
  ∀ (X n : ℕ) (H : Finset ℤ), allowed X n H →
  ∀ (p : ℕ) (h : ℤ), (p,h) ∈ observed (pool X) H n ↔
    p.Prime ∧ 2 < p ∧ h ∈ H ∧ (p:ℤ)^2 ∣ (n:ℤ)-h

def limits : Prop :=
  ∀ (H : Finset ℤ) (F : Score), (∀ s, |F s| ≤ 1) →
    Tendsto (prediction H F) atTop (𝓝 (expectation H F)) ∧
    ∀ T : ℕ, 0 < T → |expectation H F - prediction H F T| ≤ 2*H.card/(T:ℝ)

def comparison : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ, 1 < γ ∧
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (H : Finset ℤ) (b N : ℕ) (F : Score), (H.card:ℝ) ≤ D*(Nat.log 2 X:ℝ)^γ →
      Odd b → b+2*N ≤ X+2 → (∀ i < N, allowed X (b+2*i) H) → (∀ s, |F s| ≤ 1) →
      (∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) →
        |sample P H b N F - N * model P H F| ≤ C*(X:ℝ)^(28/43+ε)) ∧
      |sample (pool X) H b N F - N * expectation H F| ≤ C*(X:ℝ)^(28/43+ε)

def conclusion := complete ∧ limits ∧ comparison

end
end TowellSignedStatement
