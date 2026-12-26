import PairSingularFractions
import Mathlib.Data.Rat.Cast.Lemmas

/-! When the two pairs have the same center, the numerator is a
quadratic in the squared displacement. It has no repeated root if
the two squared rational half-widths are distinct and nonzero. -/
namespace PairSingular.Cert
variable {K : Type*} [Field K] [CharZero K]

theorem concentric {a b : ℚ} {z : K} (width : a ≠ 0 ∨ b ≠ 0)
    (ne : a^2 ≠ b^2)
    (p : z-(a:K) ≠ 0) (q : z+(a:K) ≠ 0) (s : z-(b:K) ≠ 0) (t : z+(b:K) ≠ 0)
    (hit : matchAt (z-a) (z+a) (z-b) (z+b)) : False := by
  obtain ⟨f, g⟩ := cleared p q s t hit
  have diff : (a:K)^2-(b:K)^2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  have num : 3*z^4 - ((a:K)^2+b^2)*z^2 - a^2*b^2 = 0 := by
    apply mul_left_cancel₀ diff
    linear_combination f
  have deriv : z*(6*z^2-((a:K)^2+b^2)) = 0 := by
    apply mul_left_cancel₀ diff
    linear_combination g/2
  have zn : z ≠ 0 := by
    intro zero
    have an : a ≠ 0 := by intro h; simp [zero,h] at p
    have bn : b ≠ 0 := by intro h; simp [zero,h] at s
    have neg : (a:K)^2*(b:K)^2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Rat.cast_ne_zero.mpr an))
        (pow_ne_zero _ (Rat.cast_ne_zero.mpr bn))
    simp [zero, neg] at num
  have critical := (mul_eq_zero.mp deriv).resolve_left zn
  have absurd : ((a:K)^2+b^2)^2+12*a^2*b^2 = 0 := by
    linear_combination (6*z^2-((a:K)^2+b^2))*critical - 12*num
  have positive : 0 < (a^2+b^2)^2+12*a^2*b^2 := by
    have h : 0 < a^2 + b^2 := by rcases width with h | h <;> positivity
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h.ne') (by positivity)
  exact positive.ne' (by exact_mod_cast absurd)

end PairSingular.Cert
