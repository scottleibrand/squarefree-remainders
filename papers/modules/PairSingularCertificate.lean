import PairCurveStatement
import Mathlib.Tactic.Ring

/-! An explicit Bézout identity for the numerator quintic F of the
centered inverse-square equation and its derivative G. Its linear
right side forces the common root to be rational except for the
degenerate coefficient cases analyzed separately. The check is an
identity of polynomials over any field of characteristic zero. -/
namespace PairSingular.Cert
variable {K : Type*} [Field K] [CharZero K]

def F (x y z : K) : K :=
  -z^5 + 3*y*z^4 + (2-4*x)*z^3 + (2*y-4*x*y)*z^2 +
  (12*x^2-4*x-4*y^2-1)*z - 4*x^2*y-4*x*y+4*y^3+3*y

def G (x y z : K) : K :=
  -5*z^4 + 12*y*z^3 + 3*(2-4*x)*z^2 + 2*(2*y-4*x*y)*z +
  (12*x^2-4*x-4*y^2-1)

def A (x m : K) : K :=
  (-81*x-126)*m^2 + (108*x^3+558*x^2-118*x-54)*m -
  x*(2*x-1)*(6*x+1)*(42*x-1)

def B (x m : K) : K :=
  189*m^2 + (-504*x^2-72*x+118)*m + 288*x^4+144*x^3-180*x^2+16*x+1

private def leading (x y : K) := 84*x^2+54*x*y^2-44*x-63*y^2+1

private def U (x y z : K) : K :=
  5*leading x y*z^2 + 2*y*(216*x^2-324*x*y^2+134*x+63*y^2-121)*z +
  (3528*x^3-2628*x^2*y^2-1932*x^2-1836*x*y^2+86*x+1512*y^4+1175*y^2-1)

private def V (x y z : K) : K :=
  leading x y*z^3 + y*(36*x^2-162*x*y^2+80*x+63*y^2-49)*z^2 +
  (840*x^3-612*x^2*y^2-524*x^2-480*x*y^2+54*x+378*y^4+313*y^2-1)*z +
  y*(360*x^3+108*x^2*y^2-412*x^2-252*x*y^2+46*x+147*y^2+35)

set_option maxHeartbeats 4000000 in
theorem linear {x y z : K} (disjoint : 2*x-y^2-1 ≠ 0)
    (f : F x y z = 0) (g : G x y z = 0) : A x (y^2)*z + y*B x (y^2) = 0 := by
  have cert : V x y z * G x y z - U x y z * F x y z =
      32*(2*x-y^2-1)*(A x (y^2)*z + y*B x (y^2)) := by
    unfold U V leading F G A B
    ring
  rw [f, g, mul_zero, mul_zero, sub_self] at cert
  exact (mul_eq_zero.mp cert.symm).resolve_left (mul_ne_zero (by norm_num) disjoint)

#print axioms PairSingular.Cert.linear
end PairSingular.Cert
