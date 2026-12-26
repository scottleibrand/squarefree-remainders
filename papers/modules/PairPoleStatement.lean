import PairEnergyStatement
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Int.ModEq

/-! Clear the reciprocal-square denominators only after combining
equal signed terms and canceling opposite ones. For a good tuple
at least three entries are distinct. The resulting numerator has
no remaining pole among its roots. -/
namespace PairEnergy
open Polynomial
noncomputable section

def pole (a : ℕ) : Polynomial ℤ := C (a:ℤ) - X

def Q2 (a b : ℕ) : Polynomial ℤ := (pole b)^2 - (pole a)^2

def Q3 (a b c : ℕ) : Polynomial ℤ :=
  2*(pole b*pole c)^2 - (pole a*pole c)^2 - (pole a*pole b)^2

def Q4 (a b c d : ℕ) : Polynomial ℤ :=
  (pole b*pole c*pole d)^2 + (pole a*pole c*pole d)^2 -
  (pole a*pole b*pole d)^2 - (pole a*pole b*pole c)^2

def P (n : Quad) : Polynomial ℤ :=
  let a := n.1.1
  let b := n.1.2
  let c := n.2.1
  let d := n.2.2
  if a=b then Q3 a c d
  else if c=d then Q3 c a b
  else if a=c then Q2 b d
  else if a=d then Q2 b c
  else if b=c then Q2 a d
  else if b=d then Q2 a c
  else Q4 a b c d

end
end PairEnergy
