import TowellStatement
import Mathlib.Order.Interval.Finset.Nat

/-! The indicator of complete obstruction at a finite list of shifts. -/
namespace Probe
open Finset TowellStatement
open scoped Classical
noncomputable section

def allHit (P S : Finset ℕ) (labels : Labels) :=
  ∀ s ∈ S, ∃ p ∈ P, (p,s) ∈ labels
def score (P S : Finset ℕ) (labels : Labels) : ℝ :=
  if allHit P S labels then 1 else 0
def risk (P S : Finset ℕ) := model P S (score P S)
def powers (W : ℕ) := (Ioc 0 W).image (fun e : ℕ => 2^e)

end
end Probe
