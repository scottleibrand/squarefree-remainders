import SlopeLinesBase
import EdgeBill

/-! Keeping a shift is an arbitrary test of its positive remainder. -/
namespace Slope
open Finset BinaryLayer
open scoped Classical
noncomputable section

def kept (R : ℕ → Prop) (S : Finset ℕ) (n : ℕ) := S.filter fun s => R (n-s)
def shortfall (R : ℕ → Prop) (a : ℝ) (W : ℕ) (S : Finset ℕ) (n : ℕ) :=
  Odd n ∧ (∀ s ∈ S, s < n) ∧ ((kept R S n).card:ℝ) < a*W
def marked (R : ℕ → Prop) (h k n : ℕ) :=
  (viable h k n).filter fun s => R (n-value s)

end
end Slope
