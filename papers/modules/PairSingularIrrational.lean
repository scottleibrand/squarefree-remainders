import PairSingularCoefficients
import PairSingularFractions
import Mathlib.Data.Rat.Cast.Lemmas

/-! For normalized rational poles −1±2a and 1±2b, a common root of
the cleared numerator and its derivative in any characteristic-zero
field belongs to the copy of ℚ in that field. -/
namespace PairSingular.Cert
variable {K : Type*} [Field K] [CharZero K]

private theorem root_of_linear {a b x y : ℚ} {z : K} (width : a ≠ 0 ∨ b ≠ 0)
    (hx : x = a^2+b^2) (hy : y = a^2-b^2) (sep : 2*x-y^2-1 ≠ 0)
    (f : F (x:K) (y:K) z = 0) (g : G (x:K) (y:K) z = 0) :
    ∃ r : ℚ, z = (r:K) := by
  have sep' : 2*(x:K)-(y:K)^2-1 ≠ 0 := by exact_mod_cast sep
  have eq : ↑(A x (y^2))*z + ↑(y*B x (y^2)) = 0 := by
    have h := linear sep' f g
    unfold A B at h ⊢
    push_cast
    exact h
  have ne : A x (y^2) ≠ 0 := by
    intro zero
    rw [zero, Rat.cast_zero, zero_mul, zero_add, Rat.cast_eq_zero] at eq
    exact nonzero width hx hy sep zero eq
  refine ⟨-(y*B x (y^2))/A x (y^2), ?_⟩
  rw [Rat.cast_div, Rat.cast_neg, eq_div_iff (Rat.cast_ne_zero.mpr ne), mul_comm]
  exact eq_neg_of_add_eq_zero_left eq

theorem rational_normalized {a b : ℚ} {z : K} (width : a ≠ 0 ∨ b ≠ 0)
    (sep : 2*(a^2+b^2)-(a^2-b^2)^2-1 ≠ 0)
    (p : z+1-2*(a:K) ≠ 0) (q : z+1+2*(a:K) ≠ 0)
    (s : z-1-2*(b:K) ≠ 0) (t : z-1+2*(b:K) ≠ 0)
    (hit : matchAt (z+1-2*a) (z+1+2*a) (z-1-2*b) (z-1+2*b)) :
    ∃ r : ℚ, z = (r:K) := by
  obtain ⟨sq, cb⟩ := cleared p q s t hit
  apply root_of_linear width rfl rfl sep
  · unfold F
    push_cast
    linear_combination sq/4
  · unfold G
    push_cast
    linear_combination cb/4

#print axioms PairSingular.Cert.rational_normalized
end PairSingular.Cert
