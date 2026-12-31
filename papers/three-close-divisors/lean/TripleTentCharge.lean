import TripleTent
namespace TripleCount.Tent
noncomputable section
variable {w a b u v x y : ℝ}

lemma deltaInv (hx : 0 < x) (hy : 0 < y) : y⁻¹-x⁻¹ = (x-y)/(x*y) := by
  field_simp

theorem compareInv {p q e : ℝ} (x1 : 1 ≤ x) (y1 : 1 ≤ y) (h : y ≤ x)
    (p1 : 1 ≤ p) (q1 : 1 ≤ q) (pe : 0 ≤ e) (dx : |p-x| ≤ e) (dy : |q-y| ≤ e)
    (c : p-q ≤ (1+e)*(x-y)) :
    q⁻¹-p⁻¹ ≤ (1+e)^3 * (y⁻¹-x⁻¹) := by
  have h1 : 0 < p := by linarith
  have h2 : 0 < q := by linarith
  have h3 : 0 < x := by linarith
  have h4 : 0 < y := by linarith
  have lo : x ≤ (1+e)*p := by linarith only [(abs_le.mp dx).1,mul_le_mul_of_nonneg_left p1 pe]
  have hi : y ≤ (1+e)*q := by linarith only [(abs_le.mp dy).1,mul_le_mul_of_nonneg_left q1 pe]
  rw [deltaInv h1 h2,deltaInv h3 h4,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have k := mul_le_mul lo hi h4.le (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_right c (by positivity)) (by
    linarith only [mul_le_mul_of_nonneg_left k (mul_nonneg (by positivity : 0 ≤ 1+e) (sub_nonneg.mpr h))])

/-- No division by the rate increment. At an exactly flat join, both
charges vanish. Arbitrarily small charges obey the same relative bound. -/
theorem chargeRatio (hw : 0 ≤ w) (sw : w ≤ 1) (pu : 0 ≤ u) (pv : 0 ≤ v)
    (x1 : 1 ≤ x) (y1 : 1 ≤ y) (h : y ≤ x)
    (p1 : 1 ≤ moved w a b u v x) (q1 : 1 ≤ moved w a b u v y) :
    (moved w a b u v y)⁻¹ - (moved w a b u v x)⁻¹ ≤
      (1+(u+v))^3 * (y⁻¹-x⁻¹) := by
  have small := mul_le_of_le_one_right (add_nonneg pu pv) sw
  exact compareInv x1 y1 h p1 q1 (add_nonneg pu pv)
    ((deviation hw pu pv).trans small) ((deviation hw pu pv).trans small)
    (by rw [← add_assoc];exact (diff h pu pv).2)
end
end TripleCount.Tent
#print axioms TripleCount.Tent.chargeRatio
