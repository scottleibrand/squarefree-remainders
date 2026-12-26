import PairPoleStatement
import PairSingularFractions
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! A double zero away from the poles implies matching both reciprocal
squares and reciprocal cubes. This part allows repeated poles. -/
namespace PairEnergy
open Polynomial PairSingular
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 800000 in
private theorem recover {w x y t : K}
    (hw : w ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0)
    (f : (x*y*t)^2+(w*y*t)^2-(w*x*t)^2-(w*x*y)^2 = 0)
    (df : 2*(x*y*t)*((-y + -x)*t + -(x*y)) + 2*(w*y*t)*((-y + -w)*t + -(w*y)) -
          2*(w*x*t)*((-x + -w)*t + -(w*x)) - 2*(w*x*y)*((-x + -w)*y + -(w*x)) = 0) :
    matchAt w x y t := by
  constructor
  · field_simp
    linear_combination f
  · field_simp
    linear_combination (w*x*y*t)*df/2 + (x*y*t+w*y*t+w*x*t+w*x*y)*f

theorem match_of_double {a b c d : ℕ} {z : K}
    (ha : (a:K)-z ≠ 0) (hb : (b:K)-z ≠ 0)
    (hc : (c:K)-z ≠ 0) (hd : (d:K)-z ≠ 0)
    (root : aeval z (Q4 a b c d) = 0)
    (dr : aeval z (derivative (Q4 a b c d)) = 0) :
    matchAt (z-a) (z-b) (z-c) (z-d) := by
  simp [Q4, pole] at root
  simp [Q4, pole, derivative_mul, derivative_pow, map_ofNat, -neg_sub] at dr
  simpa only [neg_one_mul, neg_sub] using (recover ha hb hc hd root dr).scale (-1)

#print axioms PairEnergy.match_of_double
end PairEnergy
