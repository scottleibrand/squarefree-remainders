import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators

/-! Univariate Stepanov construction for the trace fibers of cX+b/X².

Write q=p^n, I=q/p, and T(z)=∑_{k<n} z^(p^k). The polynomial
numerator is X^(2I) (T(cX+b/X²)−a). Its degree is 3I if c≠0.
Multiplying the j-th power by X^(2I(p-j)) gives a common denominator
X^(2q), leaving all distinct leading degrees 2q+i+Ij+qs.

The local parameter is Y with Z=X+X³Y. In characteristic p, modulo
Y^q the jump from cX+b/X² to cZ+b/Z² is a polynomial in X,Y.
The coefficient of Y^k has X-degree at most 3k. At a point of the
fiber, T(cX+b/X²)=a and Z^q=X, so each trial polynomial has the
same factor Z^(2q) times a low-degree expression in this jump. -/
namespace PairStep
open Polynomial Finset
noncomputable section
variable {K : Type*} [CommRing K]

def frobSum (p n : ℕ) (z : K) : K :=
  ∑ i ∈ range n, z^(p^i)

def block (I u : ℕ) (c b : K) : K[X] :=
  (C c*X^3+C b)^u * X^(2*(I-u))

def numerator (p n I : ℕ) (c b a : K) : K[X] :=
  (∑ i ∈ range n, block I (p^i) c b) - C a * X^(2*I)

abbrev Index (I p S : ℕ) := Fin I × Fin p × Fin S

def trial {I p S : ℕ} (q : ℕ) (F : K[X]) (z : Index I p S) : K[X] :=
  X ^ (z.1.val + q*z.2.2.val) * X ^ (2*I*(p-z.2.1.val)) * F ^ z.2.1.val

def path (x y : K) : K := x+x^3*y

def jump (q : ℕ) (c b x y : K) : K :=
  c*x^3*y - b * (y+y+x^2*y^2) * (1+x^2*y)^(q-2)

def nearby {I p S : ℕ} (n q : ℕ) (c b : K) (z : Index I p S) : K[X][X] :=
  path (C (X : K[X])) X ^ z.1.val * (C (X : K[X])) ^ z.2.2.val *
    frobSum p n (jump q (C (C c)) (C (C b)) (C X) X) ^ z.2.1.val

def combine {ι : Type*} [Fintype ι] (F : ι → K[X]) (w : ι → K) : K[X] :=
  ∑ z, C (w z) * F z

end
end PairStep
