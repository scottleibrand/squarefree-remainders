import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The reciprocal roots of a cubic, padded with zeros if the
coefficient sequence stops early. -/
namespace PairLfun
open Polynomial

private theorem cubic (u v w : ℂ) : ∃ a : ℂ, a^3+u*a^2+v*a+w=0 := by
  let Q : ℂ[X] := C u*X^2 + C v*X + C w
  have q : Q.natDegree ≤ max (max (0+2) (0+1)) 0 :=
    natDegree_add_le_of_le (natDegree_add_le_of_le
      (natDegree_mul_le_of_le (natDegree_C u).le (natDegree_X_pow 2).le)
      (natDegree_mul_le_of_le (natDegree_C v).le natDegree_X_le)) (natDegree_C w).le
  have deg : 0 < (X^3+Q).degree := by
    apply natDegree_pos_iff_degree_pos.mp
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    · decide
    rw [natDegree_X_pow]
    exact q.trans_lt (by decide)
  obtain ⟨a,h⟩ := Complex.exists_root deg
  refine ⟨a,?_⟩
  simpa only [IsRoot.def,Q,eval_add,eval_mul,eval_pow,eval_X,eval_C,add_assoc] using h

private theorem quadratic (u v : ℂ) : ∃ b : ℂ, b^2+u*b+v=0 := by
  let Q : ℂ[X] := C u*X + C v
  have q : Q.natDegree ≤ max (0+1) 0 :=
    natDegree_add_le_of_le (natDegree_mul_le_of_le (natDegree_C u).le natDegree_X_le)
      (natDegree_C v).le
  have deg : 0 < (X^2+Q).degree := by
    apply natDegree_pos_iff_degree_pos.mp
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    · decide
    rw [natDegree_X_pow]
    exact q.trans_lt (by decide)
  obtain ⟨a,h⟩ := Complex.exists_root deg
  refine ⟨a,?_⟩
  simpa only [IsRoot.def,Q,eval_add,eval_mul,eval_pow,eval_X,eval_C,add_assoc] using h

theorem reciprocal_roots (u v w : ℂ) :
    ∃ a b c : ℂ, u=-(a+b+c) ∧ v=a*b+a*c+b*c ∧ w=-(a*b*c) := by
  obtain ⟨a,h⟩ := cubic u v w
  obtain ⟨b,k⟩ := quadratic (u+a) (v+a*(u+a))
  refine ⟨a,b,-u-a-b,by ring,?_,?_⟩
  · linear_combination k
  · linear_combination h-a*k

end PairLfun
