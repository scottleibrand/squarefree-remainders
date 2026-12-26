import ProbeModel

/-! Count the shifts surviving all displayed prime-square rows. -/
namespace Slope
open Finset TowellStatement
open scoped Classical
noncomputable section

def clear (P S : Finset ℕ) (labels : Labels) :=
  S.filter fun s => ∀ p ∈ P, (p,s) ∉ labels

def low (P S : Finset ℕ) (x : ℝ) (labels : Labels) : ℝ :=
  if ((clear P S labels).card:ℝ) < x then 1 else 0

def prob (P S : Finset ℕ) (x : ℝ) :=
  model P S (low P S x)

end
end Slope
