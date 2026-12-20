import TwinGraph
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Use the four-row Sylvester matrix in both directions. A nonzero
determinant confines the quartic to a short divisor list. A zero
determinant supplies a linear graph off the common zero directions. -/
namespace PairBound.Twins
open Matrix Binary Finset

def syl (f g : Quad) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![f.a, f.b, f.c, 0;
     0, f.a, f.b, f.c;
     g.a, g.b, g.c, 0;
     0, g.a, g.b, g.c]

def cubes (z : Vec) : Fin 4 → ℤ := ![z.1^3,z.1^2*z.2,z.1*z.2^2,z.2^3]

lemma evaluate (f g : Quad) (z : Vec) :
    syl f g *ᵥ cubes z =
      ![z.1*f.eval z,z.2*f.eval z,z.1*g.eval z,z.2*g.eval z] := by
  ext j
  fin_cases j <;> simp [mulVec,dotProduct,syl,cubes,Quad.eval,Fin.sum_univ_succ] <;> ring

lemma adj_div {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℤ)
    (z : κ → ℤ) {k h : ℤ} (dv : ∀ i, k ∣ h*(A *ᵥ z) i) (j : κ) :
    k ∣ h*A.det*z j := by
  have e := congrFun (mulVec_mulVec z A.adjugate A) j
  rw [adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at e
  rw [mul_assoc,← e,mulVec,dotProduct,mul_sum]
  apply dvd_sum
  intro b _
  rw [mul_left_comm]
  exact dvd_mul_of_dvd_right (dv b) _

variable {f g : Quad} {p : Point} {h : ℤ}

theorem fixed_divisor (m : qm f g p) (eq : eqn false p = h) :
    graph f g (xy p) ∣ h^3 * (syl f g).det := by
  let K := graph f g (xy p)
  obtain ⟨a,b⟩ := values m eq
  have u : K ∣ h*g.eval (xy p) := ⟨p.s,a.symm⟩
  have v : K ∣ h*f.eval (xy p) := ⟨p.r,b.symm⟩
  have dv (j) : K ∣ h*(syl f g *ᵥ cubes (xy p)) j := by
    rw [evaluate]
    fin_cases j <;> simp <;>
      rw [mul_left_comm] <;>
      first | exact dvd_mul_of_dvd_right u _ | exact dvd_mul_of_dvd_right v _
  let Z := h*(syl f g).det
  have d1 : K ∣ Z*p.u^3 := adj_div _ _ dv 0
  have d2 : K ∣ Z*(p.u^2*p.v) := adj_div _ _ dv 1
  have d3 : K ∣ Z*p.v^3 := adj_div _ _ dv 3
  have e : h^3*(syl f g).det = Z*p.u^3*(p.u*p.s^2) -
      Z*(p.u^2*p.v)*(2*p.v*p.s*p.r)+Z*p.v^3*(p.v*p.r^2) := by
    change p.u^2*p.s-p.v^2*p.r = h at eq
    unfold Z
    rw [← eq]
    ring
  rw [e]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_left d1 _) (dvd_mul_of_dvd_left d2 _))
    (dvd_mul_of_dvd_left d3 _)

lemma singular_relation (e : (syl f g).det = 0) :
    ∃ m : Form, proper m ∧ ∀ z, right m z*f.eval z = left m z*g.eval z := by
  obtain ⟨v,vn,h⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr e
  refine ⟨⟨-v 2,-v 3,v 0,v 1⟩,?_,?_⟩
  · intro bad
    apply vn
    obtain ⟨a,b,c,d⟩ := bad
    ext i
    fin_cases i <;> simp_all
  intro z
  have eq := Matrix.dotProduct_mulVec v (syl f g) (cubes z)
  rw [h,zero_dotProduct,evaluate] at eq
  simp [dotProduct,Fin.sum_univ_succ] at eq
  simp only [left,right,Form.x,Form.y]
  linear_combination eq

lemma reduce_graph (e : (syl f g).det = 0) :
    ∃ m : Form, proper m ∧ ∀ p, qm f g p → g.eval (xy p) ≠ 0 →
      maps (left m) (right m) p := by
  obtain ⟨m,ne,t⟩ := singular_relation e
  refine ⟨m,ne,fun p s nz => ?_⟩
  apply mul_right_cancel₀ nz
  unfold qm maps at s
  linear_combination right m (xy p)*s + p.s*t (xy p)

end PairBound.Twins
