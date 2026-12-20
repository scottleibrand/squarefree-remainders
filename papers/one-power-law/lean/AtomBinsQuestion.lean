import AtomLawQuestion

namespace LocalLaw
open Finset Real Representation
open scoped Classical
noncomputable section

def binCost (D : ℕ) (z v : ℝ) :=
  if v ≤ z then 1 else min 1 ((1-(8/π^2)/sieveKeep D)*v/(v-z))

def binUpper (D : ℕ) (z : ℝ) :=
  let M := sieveMod D
  (∑ a ∈ range M, binCost D z (model D M.totient 1 a))/(M:ℝ)/2

def binClaim : Prop :=
  ∀ D : ℕ, ∀ z : ℝ, 0 ≤ z → histogram D z ≤ law z ∧ law z ≤ binUpper D z

end
end LocalLaw
