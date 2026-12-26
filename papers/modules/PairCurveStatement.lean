import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The rational obstruction to repeated roots in a signed
sum of four inverse squares. -/
namespace PairSingular

def CuspFree : Prop :=
  ∀ x y : ℚ, 0 < x → y^2 = x*(x^2+3*x+9) → x = 3

end PairSingular
