import TowellStatement

/-! All odd primes. The sample uses primes through X. The first assertion
says why it already contains every possible label. The independent model
is the limit of its finite versions, with an explicit truncation bound. -/
namespace TowellAllStatement
open TowellStatement Finset Filter
open scoped Classical Topology
noncomputable section

def pool (T : ℕ) := (range (T+1)).filter fun p => p.Prime ∧ 2 < p
def prediction (H : Finset ℕ) (F : Score) (T : ℕ) := model (pool T) H F
def expectation (H : Finset ℕ) (F : Score) := limUnder atTop (prediction H F)

def complete : Prop :=
  ∀ (X n : ℕ) (H : Finset ℕ), (∀ h ∈ H, h < n) → n ≤ X →
  ∀ p h : ℕ, (p,h) ∈ observed (pool X) H n ↔
    p.Prime ∧ 2 < p ∧ h ∈ H ∧ p^2 ∣ n-h

def limits : Prop :=
  ∀ (H : Finset ℕ) (F : Score), (∀ s, |F s| ≤ 1) →
    Tendsto (prediction H F) atTop (𝓝 (expectation H F)) ∧
    ∀ T : ℕ, 0 < T → |expectation H F - prediction H F T| ≤ 2*H.card/(T:ℝ)

def comparison : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ, 1 < γ ∧
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (H : Finset ℕ) (b N : ℕ) (F : Score), (H.card:ℝ) ≤ D*(Nat.log 2 X:ℝ)^γ →
      Odd b → (∀ h ∈ H, h < b) → b+2*N ≤ X+2 → (∀ s, |F s| ≤ 1) →
      |sample (pool X) H b N F - N * expectation H F| ≤ C*(X:ℝ)^(28/43+ε)

def conclusion := complete ∧ limits ∧ comparison

end
end TowellAllStatement
