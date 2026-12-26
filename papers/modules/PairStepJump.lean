import PairStepData
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

/-! The local expansion is an identity in any characteristic-p
commutative ring when the new parameter has q-th power zero.
All denominators have been cleared, so no division in this ring
or infinite series are needed. -/
namespace PairStep
open Polynomial Finset
variable {R K : Type*} [CommRing R] [CommRing K] {p n I : ℕ}

theorem map_frobSum (φ : K →+* R) (p n : ℕ) (z : K) :
    φ (frobSum p n z) = frobSum p n (φ z) := by
  simp only [frobSum, map_sum, map_pow]

theorem path_pow [Fact p.Prime] [CharP R p] {x y : R}
    (hx : x^(p^n) = x) (hy : y^(p^n) = 0) : path x y ^ (p^n) = x := by
  rw [path, add_pow_char_pow, mul_pow, hx, hy, mul_zero, add_zero]

theorem jump_identity [Fact p.Prime] [CharP R p] {x y c b A : R}
    (large : 2 ≤ p^n) (hy : y^(p^n) = 0) (h : x^2*A = c*x^3+b) :
    path x y ^ 2 * (A+jump (p^n) c b x y) = c*path x y ^ 3+b := by
  have inv : (1+x^2*y)^2*(1+x^2*y)^(p^n-2) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le large, add_pow_char_pow, one_pow, mul_pow,
      hy, mul_zero, add_zero]
  calc
    _ = (x^2*A)*(1+x^2*y)^2 + c*(path x y-x)*path x y^2 -
        b*((1+x^2*y)^2-1)*((1+x^2*y)^2*(1+x^2*y)^(p^n-2)) := by
          unfold jump path
          ring
    _ = _ := by rw [h, inv]; unfold path; ring

private theorem eval_block (f : K[X] →+* R) {c b : K} {A : R} {u : ℕ}
    (hu : u ≤ I) (eq : (f X)^2*A = f (C c)*(f X)^3+f (C b)) :
    f (block I u c b) = (f X)^(2*I) * A^u := by
  simp only [block, map_mul, map_add, map_pow, ← eq]
  rw [mul_pow, ← pow_mul, mul_right_comm, ← pow_add]
  have e : 2*u+2*(I-u) = 2*I := by omega
  rw [e]

theorem eval_numerator [Fact p.Prime] [CharP R p] (f : K[X] →+* R)
    {c b a : K} {A B : R}
    (hi : ∀ i < n, p^i ≤ I)
    (eq : (f X)^2*(A+B) = f (C c)*(f X)^3+f (C b))
    (zero : frobSum p n A = f (C a)) :
    f (numerator p n I c b a) = (f X)^(2*I)*frobSum p n B := by
  have all : ∑ i ∈ range n, f (block I (p^i) c b) =
      (f X)^(2*I) * (frobSum p n A + frobSum p n B) := by
    simp only [frobSum, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i h
    rw [eval_block f (hi i (mem_range.mp h)) eq, add_pow_char_pow]
  rw [numerator, map_sub, map_sum, all, zero, map_mul, map_pow]
  ring

#print axioms PairStep.eval_numerator
end PairStep
