import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

/-! Finite labelled records on consecutive odd integers. Each label is a
pair (prime, shift). Distinct shifts at the same residue keep their labels.
The score may read every pair and may change with the parameters. -/
namespace TowellStatement
open Finset Filter
open scoped Classical
noncomputable section

abbrev Labels := Finset (ℕ × ℕ)
abbrev Score := Labels → ℝ

def observed (P H : Finset ℕ) (n : ℕ) : Labels :=
  (P ×ˢ H).filter fun x => x.2 ≡ n [MOD x.1^2]

def row (H : Finset ℕ) (p t : ℕ) : Labels := observed {p} H t

/-- Draw one independent uniform residue modulo each prime square.
The largest prime is drawn first. -/
def model (P H : Finset ℕ) (F : Score) : ℝ :=
  if hp : P.Nonempty then
    let p := P.max' hp
    (∑ t ∈ range (p^2), model (P.erase p) H (fun s => F (s ∪ row H p t))) / (p:ℝ)^2
  else F ∅
termination_by P.card
decreasing_by exact card_erase_lt_of_mem (max'_mem P hp)

def sample (P H : Finset ℕ) (b N : ℕ) (F : Score) :=
  ∑ i ∈ range N, F (observed P H (b+2*i))

/-- The last odd input, if any, is b+2*N-2. Shifts are nonnegative
and the first remainder at each shift is positive. No parity assumption
on shifts or size restriction on individual odd primes is required. -/
def conclusion : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ, 1 < γ ∧
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (P H : Finset ℕ) (b N : ℕ) (F : Score),
      (∀ p ∈ P, p.Prime ∧ 2 < p) → (H.card:ℝ) ≤ D*(Nat.log 2 X:ℝ)^γ →
      Odd b → (∀ h ∈ H, h < b) → b+2*N ≤ X+2 → (∀ s, |F s| ≤ 1) →
      |sample P H b N F - N * model P H F| ≤ C*(X:ℝ)^(28/43+ε)

end
end TowellStatement
