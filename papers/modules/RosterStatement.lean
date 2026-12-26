import TowellStatement

/-! A short description of almost all prime-square hits, uniformly
in the size of the prescribed shift set. The list of retained primes
may change with the input. A lost shift is counted only once. -/
namespace RosterStatement
open Finset Filter TowellStatement
open scoped Classical
noncomputable section

def weight (A : Finset ℕ) : ℝ := ∏ p ∈ A, (p:ℝ)
def seen (P S : Finset ℕ) (n : ℕ) := (observed P S n).image Prod.fst
def missed (P A S : Finset ℕ) (n : ℕ) :=
  S.filter (fun s => ∃ p ∈ P, p ∉ A ∧ s ≡ n [MOD p^2])
def difficult (P S : Finset ℕ) (η M : ℝ) (n : ℕ) :=
  ∀ A ⊆ P, weight A ≤ M → η*S.card < ((missed P A S n).card:ℝ)
def costly (M : ℝ) (l : Labels) : ℝ :=
  if M < weight (l.image Prod.fst) then 1 else 0

def exceptions (X : ℕ) (P S : Finset ℕ) (η M : ℝ) :=
  (Icc 1 X).filter fun n => Odd n ∧ (∀ s ∈ S, s < n) ∧ difficult P S η M n

def conclusion : Prop :=
  ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) → ∀ S : Finset ℕ,
      ∀ M : ℝ, 1 ≤ M → M ≤ X →
        ((exceptions X P S η M).card:ℝ) ≤
          C*((X:ℝ)/M^(1-ε) + (X:ℝ)^(28/43+ε))

end
end RosterStatement
