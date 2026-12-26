import PairSingularIrrational
import PairSingularConcentric

/-! Move the midpoint of the pair centers to zero. If the centers
differ, scale their distance to two. The separation factor in the
linear certificate is a product of the four cross differences. -/
namespace PairSingular.Cert
variable {K : Type*} [Field K] [CharZero K]
variable {a b c d : ℚ} {r : K}

private theorem sep {D : ℚ} (dn : D ≠ 0) (eq : D = c+d-a-b)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    2*(((a-b)/D)^2+((c-d)/D)^2)-(((a-b)/D)^2-((c-d)/D)^2)^2-1 ≠ 0 := by
  have factor : 2*(((a-b)/D)^2+((c-d)/D)^2)-(((a-b)/D)^2-((c-d)/D)^2)^2-1 =
      -16*(a-c)*(a-d)*(b-c)*(b-d)/D^4 := by
    field_simp
    rw [eq]
    ring
  rw [factor]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (sub_ne_zero.mpr ac)) (sub_ne_zero.mpr ad)) (sub_ne_zero.mpr bc))
      (sub_ne_zero.mpr bd)) (pow_ne_zero _ dn)

private theorem equal_centers (zero : c+d-a-b = 0)
    (width : a ≠ b ∨ c ≠ d) (ac : a ≠ c) (ad : a ≠ d)
    (p : r-a ≠ 0) (q : r-b ≠ 0) (s : r-c ≠ 0) (t : r-d ≠ 0)
    (hit : matchAt (r-a) (r-b) (r-c) (r-d)) : False := by
  have same : (c:K)+d-a-b = 0 := by exact_mod_cast zero
  have diff : (a-b)^2 ≠ (c-d)^2 := by
    intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact ac (by linarith)
    · exact ad (by linarith)
  let z := 2*r-a-b
  have l : z-↑(a-b) = 2*(r-a) := by dsimp [z]; push_cast; ring
  have m : z+↑(a-b) = 2*(r-b) := by dsimp [z]; push_cast; ring
  have n : z-↑(c-d) = 2*(r-c) := by dsimp [z]; push_cast; linear_combination same
  have o' : z+↑(c-d) = 2*(r-d) := by dsimp [z]; push_cast; linear_combination same
  apply concentric (z := z) (width.imp sub_ne_zero.mpr sub_ne_zero.mpr) diff
  · rw [l]; exact mul_ne_zero (by norm_num) p
  · rw [m]; exact mul_ne_zero (by norm_num) q
  · rw [n]; exact mul_ne_zero (by norm_num) s
  · rw [o']; exact mul_ne_zero (by norm_num) t
  · rw [l,m,n,o']
    exact hit.scale 2

theorem rational_root (width : a ≠ b ∨ c ≠ d) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d)
    (p : r-a ≠ 0) (q : r-b ≠ 0) (s : r-c ≠ 0) (t : r-d ≠ 0)
    (hit : matchAt (r-a) (r-b) (r-c) (r-d)) :
    ∃ z : ℚ, r = (z:K) := by
  let D := c+d-a-b
  by_cases eq : D = 0
  · exact (equal_centers eq width ac ad p q s t hit).elim
  have dn : (D:K) ≠ 0 := Rat.cast_ne_zero.mpr eq
  have inv : ((c:K)+d-a-b)*(D:K)⁻¹ = 1 := by
    convert mul_inv_cancel₀ dn using 2
    simp only [D, Rat.cast_add, Rat.cast_sub]
  let z := (4*r-a-b-c-d)/D
  have l : z+1-2*↑((a-b)/D) = (4/(D:K))*(r-a) := by
    rw [show z = (4*r-a-b-c-d)/D from rfl, Rat.cast_div, Rat.cast_sub a b]
    simp only [div_eq_mul_inv]
    linear_combination -inv
  have m : z+1+2*↑((a-b)/D) = (4/(D:K))*(r-b) := by
    rw [show z = (4*r-a-b-c-d)/D from rfl, Rat.cast_div, Rat.cast_sub a b]
    simp only [div_eq_mul_inv]
    linear_combination -inv
  have n : z-1-2*↑((c-d)/D) = (4/(D:K))*(r-c) := by
    rw [show z = (4*r-a-b-c-d)/D from rfl, Rat.cast_div, Rat.cast_sub c d]
    simp only [div_eq_mul_inv]
    linear_combination inv
  have o' : z-1+2*↑((c-d)/D) = (4/(D:K))*(r-d) := by
    rw [show z = (4*r-a-b-c-d)/D from rfl, Rat.cast_div, Rat.cast_sub c d]
    simp only [div_eq_mul_inv]
    linear_combination inv
  have scale : 4/(D:K) ≠ 0 := div_ne_zero (by norm_num) dn
  have rational : ∃ y : ℚ, z = (y:K) := by
    apply rational_normalized (width.imp (fun h => div_ne_zero (sub_ne_zero.mpr h) eq)
      (fun h => div_ne_zero (sub_ne_zero.mpr h) eq)) (sep eq rfl ac ad bc bd)
    · rw [l]; exact mul_ne_zero scale p
    · rw [m]; exact mul_ne_zero scale q
    · rw [n]; exact mul_ne_zero scale s
    · rw [o']; exact mul_ne_zero scale t
    · rw [l,m,n,o']
      exact hit.scale _
  obtain ⟨y, hy⟩ := rational
  refine ⟨(y*D+a+b+c+d)/4, ?_⟩
  have clear := (div_eq_iff dn).mp hy
  push_cast
  linear_combination clear/4

#print axioms PairSingular.Cert.rational_root
end PairSingular.Cert
