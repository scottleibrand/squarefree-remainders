import AtomZeroQuestion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Totient

/-! Cumulative proportions count odd inputs and divide by all
integers. Multiply by two for the conditional distribution. -/
namespace LocalLaw
open Finset Filter Real Representation
open scoped Classical Topology
noncomputable section

def sievePrimes (D : ℕ) := (range (D+1)).filter (fun p => p.Prime ∧ 2 < p)
def sieveMod (D : ℕ) := ∏ p ∈ sievePrimes D, p^2
def sieveKeep (D : ℕ) := ∏ p ∈ sievePrimes D, (1-1/(p:ℝ)^2)

def histogram (D : ℕ) (z : ℝ) : ℝ :=
  let M := sieveMod D
  (((range M).filter (fun n => model D M.totient 1 n ≤ z)).card:ℝ)/M/2

def law (z : ℝ) := ⨆ D : ℕ, histogram D z

def estimate (D : ℕ) (z t : ℝ) :=
  histogram D t + (1/2 - histogram D t) * (1 - (8/π^2)/sieveKeep D) * t / (t-z)

def lawClaim : Prop :=
  Monotone law ∧ ContinuousOn law (Set.Ici 0) ∧ law 1 = 1/2 ∧
  (law 0 ≤ 2/(10:ℝ)^514) ∧ (0 < law 0 ↔ finiteCover) ∧
  (∀ D : ℕ, ∀ z t : ℝ, 0 ≤ z → z < t → histogram D z ≤ law z ∧ law z ≤ estimate D z t) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ D : ℕ in atTop, ∀ z : ℝ, |histogram D z - law z| ≤ ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ z : ℝ, |smallRate z X - law z| ≤ ε)

end
end LocalLaw
