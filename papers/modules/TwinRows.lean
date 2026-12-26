import IntKernel
import PairForms
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.Reflection
import Mathlib.Tactic.FinCases

/-! Integral column transformations for the two determinants.
The center l is a scaled integer and every operation is exact. -/
namespace PairBound.Twins
open Matrix

def row6 (p : Point) : Fin 6 → ℤ :=
  ![p.v^2*p.s, p.u*p.v*p.s, p.u^2*p.s, p.v^2*p.r, p.u*p.v*p.r, p.u^2*p.r]

def row4 (p : Point) : Fin 4 → ℤ := ![p.v*p.s,p.u*p.s,p.v*p.r,p.u*p.r]

def W6 (c : ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, -c, c^2, 0, -c^3, -c^4;
     0, 1, -2*c, 0, 3*c^2, 2*c^3;
     0, 0, 1, -1, -2*c, -c^2;
     0, 0, 0, 1, -c, c^2;
     0, 0, 0, 0, 1, -2*c;
     0, 0, 0, 0, 0, 1]

def W4 (c : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, -c, c^2, c^3;
     0, 1, -2*c, -c^2;
     0, 0, 1, -c;
     0, 0, 0, 1]

lemma det6 (c : ℤ) : (W6 c).det = 1 := by
  have tri : (W6 c).IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
  rw [det_of_isUpperTriangular tri]
  exact Finset.prod_eq_one fun i _ => by fin_cases i <;> rfl

lemma det4 (c : ℤ) : (W4 c).det = 1 := by
  have tri : (W4 c).IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
  rw [det_of_isUpperTriangular tri]
  exact Finset.prod_eq_one fun i _ => by fin_cases i <;> rfl

def delta (c : ℤ) (p : Point) := p.u - c*p.v
def err (p : Point) := p.v^2*p.r-p.u^2*p.s
def centered6 (c : ℤ) (p : Point) : Fin 6 → ℤ :=
  let d := delta c p
  ![p.v^2*p.s, d*p.v*p.s, d^2*p.s, err p,
    d*p.v*p.r - c^2*d*p.v*p.s - 2*c*d^2*p.s, d^2*p.r-c^2*d^2*p.s]

def centered4 (c : ℤ) (p : Point) : Fin 4 → ℤ :=
  let d := delta c p
  ![p.v*p.s,d*p.s,p.v*p.r-c^2*p.v*p.s-2*c*d*p.s,d*p.r-c^2*d*p.s]

set_option maxHeartbeats 800000 in
lemma columns6 (c : ℤ) (p : Point) (j : Fin 6) :
    ∑ i, row6 p i * W6 c i j = centered6 c p j := by
  fin_cases j <;> simp [Fin.sum_univ_succ,row6,W6,centered6,delta,err] <;> ring

lemma columns4 (c : ℤ) (p : Point) (j : Fin 4) :
    ∑ i, row4 p i * W4 c i j = centered4 c p j := by
  fin_cases j <;> simp [Fin.sum_univ_succ,row4,W4,centered4,delta] <;> ring

end PairBound.Twins
