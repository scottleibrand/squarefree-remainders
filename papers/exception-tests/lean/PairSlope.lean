import PairRational

/-! Cancellation for a pair of ratios close to an affine map. -/
namespace PairBound
noncomputable section

structure Near (δ η t x y : ℝ) : Prop where
  small : |x| ≤ δ
  bound : |y| ≤ δ
  approx : |t*x| ≤ δ
  error : |y-t*x| ≤ η

variable {δ η t x y z w : ℝ}

lemma product_error (p : Near δ η t x y) (q : Near δ η t z w) :
    |y*w-(t*x)*(t*z)| ≤ 2*δ*η := by
  rw [show y*w-(t*x)*(t*z) = (y-t*x)*w + (t*x)*(w-t*z) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul p.error q.bound (abs_nonneg _) ((abs_nonneg _).trans p.error))
    (mul_le_mul p.approx q.error (abs_nonneg _) ((abs_nonneg _).trans p.approx))).trans
  exact le_of_eq (by ring)

theorem cancellation {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℝ}
    (p : Near δ η t x₁ y₁) (q : Near δ η t x₂ y₂)
    (r : Near δ η t x₃ y₃) (s : Near δ η t x₄ y₄) :
    |x₁*x₂*y₃*y₄ - x₃*x₄*y₁*y₂| ≤ 4*δ^3*η := by
  have dp := (abs_nonneg _).trans p.small
  have ep := (abs_nonneg _).trans p.error
  rw [show x₁*x₂*y₃*y₄ - x₃*x₄*y₁*y₂ =
    x₁*x₂*(y₃*y₄-(t*x₃)*(t*x₄)) - x₃*x₄*(y₁*y₂-(t*x₁)*(t*x₂)) by ring]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul (x₃*x₄),abs_mul x₁,abs_mul x₃]
  apply (add_le_add (mul_le_mul (mul_le_mul p.small q.small (abs_nonneg _) dp)
    (product_error r s) (abs_nonneg _) (mul_nonneg dp dp))
    (mul_le_mul (mul_le_mul r.small s.small (abs_nonneg _) dp)
    (product_error p q) (abs_nonneg _) (mul_nonneg dp dp))).trans
  exact le_of_eq (by ring)

end
end PairBound
