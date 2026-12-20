import AtomBinsQuestion

namespace LocalLaw
open Finset Real Representation
open scoped Classical
noncomputable section

def roundedCost (D Q : ℕ) (z v : ℝ) :=
  if v ≤ z then 1 else
    min 1 ((⌈(Q:ℝ)*((1 - (8/3.14159265358979323847^2)/sieveKeep D)*v/(v-z))⌉₊:ℝ)/Q)

def roundedUpper (D Q : ℕ) (z : ℝ) :=
  let M := sieveMod D
  (∑ a ∈ range M, roundedCost D Q z (model D M.totient 1 a))/(M:ℝ)/2

def roundedClaim : Prop :=
  ∀ D Q : ℕ, 0 < Q → ∀ z : ℝ, 0 ≤ z →
    histogram D z ≤ law z ∧ law z ≤ roundedUpper D Q z

end
end LocalLaw
