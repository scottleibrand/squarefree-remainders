import PairCurveStatement

/-! A pair of equal sums of squares and of cubes gives a rational
point on a fixed cubic. The only allowed positive abscissa forces
the two pairs to agree in reverse order. -/
namespace PairSingular

theorem no_pair (curve : CuspFree) {x y u v : ℚ}
    (xu : x ≠ u) (yv : y ≠ v) (xv : x ≠ v)
    (sq : x^2+y^2 = u^2+v^2) (cube : x^3+y^3 = u^3+v^3) : False := by
  have nz := sub_ne_zero.mpr yv
  let d := (x-u)/(y-v)
  have diff : d*(y-v) = x-u := div_mul_cancel₀ _ nz
  have sum : d*(x+u)+(y+v) = 0 := by
    apply mul_right_cancel₀ nz
    linear_combination sq + (x+u)*diff
  have ne : d+1 ≠ 0 := by
    intro eq
    apply xv
    linear_combination ((x+u)*eq - sum + (y-v)*eq - diff) / 2
  have third : d*(3*(x+u)^2+(x-u)^2)+(3*(y+v)^2+(y-v)^2) = 0 := by
    apply mul_right_cancel₀ nz
    linear_combination 4*cube + (3*(x+u)^2+(x-u)^2)*diff
  have cusp : 3*(y+v)^2+d*(d^2-d+1)*(y-v)^2 = 0 := by
    apply mul_left_cancel₀ ne
    linear_combination d*third - 3*(d*(x+u)-(y+v))*sum + d^2*(d*(y-v)+(x-u))*diff
  have neg : d < 0 := by
    have dn : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr xu) nz
    by_contra! nn
    have dp := lt_of_le_of_ne nn (Ne.symm dn)
    have quad : 0 < d^2-d+1 := by nlinarith [sq_nonneg (2*d-1)]
    have impossible : 0 < 3*(y+v)^2+d*(d^2-d+1)*(y-v)^2 :=
      add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos (mul_pos dp quad) (sq_pos_of_ne_zero nz))
    exact impossible.ne' cusp
  have on_curve : (9*(y+v)/(y-v))^2 = (-3*d)*((-3*d)^2+3*(-3*d)+9) := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 nz)]
    linear_combination 27*cusp
  exact ne (by linarith [curve _ _ (by linarith : 0 < -3*d) on_curve])

theorem no_rational_root (curve : CuspFree) {a b c d r : ℚ}
    (ac : a ≠ c) (bd : b ≠ d) (ad : a ≠ d)
    (sq : ((r-a)⁻¹)^2 + ((r-b)⁻¹)^2 = ((r-c)⁻¹)^2 + ((r-d)⁻¹)^2)
    (cube : ((r-a)⁻¹)^3 + ((r-b)⁻¹)^3 = ((r-c)⁻¹)^3 + ((r-d)⁻¹)^3) : False :=
  no_pair curve (by simpa using ac) (by simpa using bd) (by simpa using ad) sq cube

#print axioms PairSingular.no_pair
#print axioms PairSingular.no_rational_root
end PairSingular
