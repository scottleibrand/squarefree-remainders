import RosterStatement

/-! A finite probability law on tests, allowing repeated shifts.
A single retained set A of primes works for every bounded score
of an index and the full set of primes hitting that index.
The set A may depend on the input n. -/
namespace WeightedRosterStatement
open Finset Filter
open RosterStatement (weight)
open scoped Classical
noncomputable section
universe u

def labels (P : Finset ℕ) (s n : ℕ) := P.filter fun p => s ≡ n [MOD p^2]

variable {ι : Type u}

def probability (I : Finset ι) (w : ι → ℝ) : Prop :=
  (∀ i ∈ I, 0 ≤ w i) ∧ ∑ i ∈ I, w i = 1

def support (I : Finset ι) (w : ι → ℝ) (f : ι → ℕ) :=
  (I.filter fun i => 0 < w i).image f

/-- Count each index once if its hit set changes, even if several
different primes were lost. -/
def loss (I : Finset ι) (w : ι → ℝ) (f : ι → ℕ) (P A : Finset ℕ) (n : ℕ) :=
  ∑ i ∈ I, if labels P (f i) n = labels A (f i) n then 0 else w i

def mean (I : Finset ι) (w : ι → ℝ) (f : ι → ℕ) (P : Finset ℕ) (n : ℕ)
    (F : ι → Finset ℕ → ℝ) := ∑ i ∈ I, w i * F i (labels P (f i) n)

def accurate (I : Finset ι) (w : ι → ℝ) (f : ι → ℕ) (P A : Finset ℕ) (n : ℕ) (η : ℝ) :=
  ∀ F : ι → Finset ℕ → ℝ, (∀ i ∈ I, ∀ L, 0 ≤ F i L ∧ F i L ≤ 1) →
    |mean I w f P n F - mean I w f A n F| ≤ η

def difficult (I : Finset ι) (w : ι → ℝ) (f : ι → ℕ) (P : Finset ℕ) (η M : ℝ) (n : ℕ) :=
  ∀ A ⊆ P, weight A ≤ M → η < loss I w f P A n

def exceptions (X : ℕ) (I : Finset ι) (w : ι → ℝ) (f : ι → ℕ)
    (P : Finset ℕ) (η M : ℝ) :=
  (Icc 1 X).filter fun n =>
    Odd n ∧ (∀ s ∈ support I w f, s < n) ∧ difficult I w f P η M n

def coupling : Prop :=
  ∀ (ι : Type u) (I : Finset ι) (w : ι → ℝ), (∀ i ∈ I, 0 ≤ w i) →
    ∀ (f : ι → ℕ) (P A : Finset ℕ) (n : ℕ) (η : ℝ),
      loss I w f P A n ≤ η ↔ accurate I w f P A n η

/-- The constants and the starting point are uniform over all finite
laws, shift maps and prime sets, and over budgets between 1 and X. -/
def compression : Prop :=
  ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (ι : Type u) (I : Finset ι) (w : ι → ℝ), probability I w → ∀ f : ι → ℕ,
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) → ∀ M : ℝ, 1 ≤ M → M ≤ X →
      ((exceptions X I w f P η M).card:ℝ) ≤
        C*((X:ℝ)/M^(1-ε) + (X:ℝ)^(28/43+ε))

def conclusion : Prop := coupling.{u} ∧ compression.{u}

end
end WeightedRosterStatement
