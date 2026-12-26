import PairPoleStatement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The numerator equation follows by cancelling units, also for composite q. -/
namespace PairEnergy
open Polynomial

private theorem remove_unit {q : ℕ} {x : ZMod q} (h : IsUnit x)
    (rest t : ZMod q) (eq : t = rest*x) :
    t^2*(x⁻¹)^2 = rest^2 := by
  rw [← mul_pow, eq, mul_assoc, ZMod.mul_inv_of_unit _ h, mul_one]

private theorem clear_two {q : ℕ} {w x : ZMod q} (hw : IsUnit w) (hx : IsUnit x)
    (same : (w⁻¹)^2=(x⁻¹)^2) : x^2-w^2=0 := by
  have h := congrArg (fun a => (w*x)^2*a) same
  rw [remove_unit hw x _ (by ring), remove_unit hx w _ rfl] at h
  exact sub_eq_zero.mpr h

private theorem clear_three {q : ℕ} {w x y : ZMod q} (hw : IsUnit w) (hx : IsUnit x)
    (hy : IsUnit y) (same : (w⁻¹)^2+(w⁻¹)^2=(x⁻¹)^2+(y⁻¹)^2) :
    2*(x*y)^2-(w*y)^2-(w*x)^2=0 := by
  have h := congrArg (fun a => (w*x*y)^2*a) same
  rw [mul_add, mul_add, remove_unit hw (x*y) _ (by ring), remove_unit hx (w*y) _ (by ring),
    remove_unit hy (w*x) _ rfl] at h
  linear_combination h

private theorem clear_four {q : ℕ} {w x y z : ZMod q} (hw : IsUnit w) (hx : IsUnit x)
    (hy : IsUnit y) (hz : IsUnit z) (same : (w⁻¹)^2+(x⁻¹)^2=(y⁻¹)^2+(z⁻¹)^2) :
    (x*y*z)^2+(w*y*z)^2-(w*x*z)^2-(w*x*y)^2=0 := by
  have h := congrArg (fun a => (w*x*y*z)^2*a) same
  rw [mul_add, mul_add, remove_unit hw (x*y*z) _ (by ring), remove_unit hx (w*y*z) _ (by ring),
    remove_unit hy (w*x*z) _ (by ring), remove_unit hz (w*x*y) _ rfl] at h
  linear_combination h

theorem poly_of_admissible {q : ℕ} {n : Quad} {a : ℕ} (h : admissible q n a) :
    (P n).eval (a:ℤ) ≡ 0 [ZMOD q] := by
  obtain ⟨⟨w,x⟩,⟨y,z⟩⟩ := n
  have hw := h.2.1 w (by simp [entries])
  have hx := h.2.1 x (by simp [entries])
  have hy := h.2.1 y (by simp [entries])
  have hz := h.2.1 z (by simp [entries])
  have e := h.2.2
  dsimp only [invsq] at e
  rw [← ZMod.intCast_eq_intCast_iff _ _ q, Int.cast_zero]
  dsimp only [P]
  split
  · next wx =>
    subst x
    simpa [Q3, pole] using clear_three hw hy hz e
  split
  · next yz =>
    subst z
    simpa [Q3, pole] using clear_three hy hw hx e.symm
  split
  · next wy =>
    subst y
    simpa [Q2, pole] using clear_two hx hz (add_left_cancel e)
  split
  · next wz =>
    subst z
    rw [add_comm _ ((↑w-↑a : ZMod q)⁻¹^2)] at e
    simpa [Q2, pole] using clear_two hx hy (add_left_cancel e)
  split
  · next xy =>
    subst y
    rw [add_comm _ ((↑x-↑a : ZMod q)⁻¹^2)] at e
    simpa [Q2, pole] using clear_two hw hz (add_left_cancel e)
  split
  · next xz =>
    subst z
    simpa [Q2, pole] using clear_two hw hy (add_right_cancel e)
  simpa [Q4, pole] using clear_four hw hx hy hz e

#print axioms PairEnergy.poly_of_admissible
end PairEnergy
