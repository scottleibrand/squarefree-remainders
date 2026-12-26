import PairCurveStatement
import Mathlib.Tactic.Ring

/-! Four nonzero denominators, grouped by sign. A common scaling
does not affect equality of sums of reciprocal powers. After grouping
each pair around its own center, clear denominators once to obtain
a polynomial equation and its derivative. -/
namespace PairSingular
variable {K : Type*} [Field K] [CharZero K]

def matchAt (p q s t : K) : Prop :=
  (p⁻¹)^2+(q⁻¹)^2=(s⁻¹)^2+(t⁻¹)^2 ∧ (p⁻¹)^3+(q⁻¹)^3=(s⁻¹)^3+(t⁻¹)^3

omit [CharZero K] in
theorem matchAt.scale {p q s t : K} (h : matchAt p q s t) (c : K) :
    matchAt (c*p) (c*q) (c*s) (c*t) := by
  unfold matchAt
  simp only [mul_inv, mul_pow, ← mul_add, h.1, h.2, and_self]

theorem cleared {u v a b : K}
    (p : u-a ≠ 0) (q : u+a ≠ 0) (s : v-b ≠ 0) (t : v+b ≠ 0)
    (hit : matchAt (u-a) (u+a) (v-b) (v+b)) :
    (u^2+a^2)*(v^2-b^2)^2 - (v^2+b^2)*(u^2-a^2)^2 = 0 ∧
    2*u*(v^2-b^2)^2 + 4*v*(u^2+a^2)*(v^2-b^2) -
      2*v*(u^2-a^2)^2 - 4*u*(v^2+b^2)*(u^2-a^2) = 0 := by
  obtain ⟨sq, cb⟩ := hit
  field_simp at sq cb
  have f : (u^2+a^2)*(v^2-b^2)^2 - (v^2+b^2)*(u^2-a^2)^2 = 0 := by
    linear_combination sq/2
  refine ⟨f, ?_⟩
  have ne : (u^2-a^2)*(v^2-b^2) ≠ 0 := by
    rw [sq_sub_sq, sq_sub_sq]
    exact mul_ne_zero (mul_ne_zero q p) (mul_ne_zero t s)
  apply mul_left_cancel₀ ne
  linear_combination (4*u*(v^2-b^2)+4*v*(u^2-a^2))*f - cb

end PairSingular
