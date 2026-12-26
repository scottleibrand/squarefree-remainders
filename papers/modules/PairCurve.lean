import PairCurveShift
import PairCurveLift
import PairCurveBezout
import PairCurveSmall

/-! Elementary descent on the rational obstruction curve. The two
height estimates use explicit integer Bézout identities. The final
small-height check reduces entirely in the kernel. -/
namespace PairSingular
namespace Curve

private theorem ratio {z : ℚ} {a b : ℕ} (bp : 0 < b) (fr : z=a/(b:ℚ)) :
    quartic z=(top a b : ℚ)/(bot a b:ℚ) := by
  have n : (top a b:ℚ) = ((a:ℚ)^2-9*b^2)^2 := by
    rw [← Int.cast_natCast, cast_top]
    push_cast
    rfl
  rw [quartic,fr,n,bot]
  push_cast
  field_simp

theorem lift_cost {z x : ℚ} (zp : 0 < z) (xp : 0 < x) (e : x=quartic z) :
    height z ^ 4 ≤ 5832 * height x := by
  obtain ⟨a,b,ap,bp,co,fr,h⟩ := parts zp
  have dp : 0 < bot a b := by unfold bot; positivity
  obtain ⟨k,_,n,d,sz⟩ := scale xp dp (e.trans (ratio bp fr))
  have lim := Nat.mul_le_mul_right (height x) (cancellation co n d)
  rw [h]
  exact (growth a b).trans (by omega)

theorem descend {x y : ℚ} (xp : 0 < x) (ne : x ≠ 3)
    (ey : y^2=x*(x^2+3*x+9)) :
    ∃ z u : ℚ, 0 < z ∧ z ≠ 3 ∧ u^2=z*(z^2+3*z+9) ∧ height z < height x := by
  obtain ⟨q,v,qp,sq,eq,cost⟩ := shift xp ne ey
  obtain ⟨z,u,zp,zn,eu,ez⟩ := lift qp sq eq
  refine ⟨z,u,zp,zn,eu,?_⟩
  by_contra! ge
  have lim : height x ^ 4 ≤ 17496 * height x :=
    (Nat.pow_le_pow_left ge 4).trans ((lift_cost zp qp ez).trans (by omega))
  have small3 : height x ^ 3 ≤ 17496 := by
    apply le_of_mul_le_mul_right _ (height_pos x)
    rwa [← pow_succ]
  apply ne
  apply small xp ey
  by_contra! h
  have b := Nat.pow_le_pow_left (show 26 ≤ height x from h) 3
  omega

end Curve
open Curve

theorem cusp_free : CuspFree := by
  classical
  intro x y xp ey
  by_contra ne
  let Bad (n : ℕ) := ∃ q v : ℚ, 0 < q ∧ q ≠ 3 ∧ v^2=q*(q^2+3*q+9) ∧ height q=n
  have h : ∃ n, Bad n := ⟨_,x,y,xp,ne,ey,rfl⟩
  obtain ⟨q,v,qp,qn,eq,s⟩ := Nat.find_spec h
  obtain ⟨z,u,zp,zn,eu,lt⟩ := descend qp qn eq
  exact lt.not_ge (s.trans_le (Nat.find_min' h ⟨z,u,zp,zn,eu,rfl⟩))

#print axioms cusp_free
end PairSingular
