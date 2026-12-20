import FibreQuestion

/-! Additional statements for the existing mathlib-only question file.
Both failure predicates test e = 0 whenever 1 < n. -/
namespace ExceptionQuestion
open Finset Filter
open scoped Classical
noncomputable section

def slab (L : ℕ) := Ioc ((2:ℕ)^L) (2^(L+1))
def allIn (L : ℕ) : ℝ := ((slab L).filter exceptional).card
def sampleIn (c L : ℕ) : ℝ :=
  ((slab L).filter fun n => Squarefree n ∧ n ≡ c [MOD 36] ∧ exceptional n).card

def sharperSquarefree := test Squarefree (28/43)

def varyingClass := ∀ β : ℝ, 28/43 < β → (bound E β ↔
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ L : ℕ in atTop, ∃ c : ℕ, c.Coprime 36 ∧
    sampleIn c L ≤ K*((2:ℝ)^L)^β)

def localInequality := ∀ ε : ℝ, 0 < ε →
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ L : ℕ in atTop, ∀ c : ℕ, c.Coprime 36 →
    allIn (L+6) ≤ 2304*sampleIn c L + K*((2:ℝ)^L)^(28/43+ε)

end
end ExceptionQuestion
