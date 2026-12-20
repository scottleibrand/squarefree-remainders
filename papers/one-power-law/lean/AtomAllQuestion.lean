import AtomQuestion

/-! Exact perfect success, with no tolerance. The density here is
per integer in the ambient interval. The product is over odd primes. -/

namespace LocalLaw
open Finset Filter
open scoped Classical Topology
noncomputable section

def perfect (n : ℕ) :=
  1 < n ∧ Odd n ∧ ∀ e : ℕ, 0 < e → 2^e < n → Squarefree (n - 2^e)

def allRate (X : ℕ) : ℝ :=
  (((Ioc 0 X).filter perfect).card:ℝ)/X

def allProduct (B : ℕ) : ℝ :=
  (∏ p ∈ range (B+1), (1-weight p))/2

def allClaim : Prop :=
  dichotomy ∧
  ∃ c : ℝ, 0 ≤ c ∧ Tendsto allProduct atTop (𝓝 c) ∧ Tendsto allRate atTop (𝓝 c) ∧
    (0 < c ↔ Summable weight) ∧ ((∃ z : ℝ, 0 < z ∧ mass z) ↔ 0 < c)

end
end LocalLaw
