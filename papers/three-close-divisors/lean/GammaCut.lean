import TangentFree
namespace Tangent
open MeasureTheory Real Set Filter
open scoped Nat
noncomputable section

def simplex (x : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => before x (simplex x n)

lemma simplexEnv {r : ℝ} (hr : 0 < r) (x : ℝ) (n : ℕ) :
    Envelope r (simplex x n) := by
  induction n with
  | zero =>
    refine ⟨fun _ => zero_le_one,measurable_const,fun a =>
      ⟨exp (-(r*a)),(exp_pos _).le,fun y hy => ?_⟩⟩
    rw [←exp_add]
    exact one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left hy hr.le])
  | succ n ih => exact ih.left hr _

theorem simplexEq (n : ℕ) {x y : ℝ} (h : x ≤ y) :
    simplex x n y = (y-x)^n / (Nat.factorial n : ℝ) := by
  induction n generalizing y with
  | zero => simp [simplex]
  | succ n ih =>
    rw [simplex,before,shiftIoc _ _ _ x,sub_self]
    have e : (∫ z in Ioc 0 (y-x), simplex x n (x+z)) =
        ∫ z in Ioc 0 (y-x), z^n / (Nat.factorial n : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
      rw [ih (le_add_of_nonneg_right hz.1.le),add_sub_cancel_left]
    rw [e,integral_div,←intervalIntegral.integral_of_le (sub_nonneg.mpr h),integral_pow,
      zero_pow (by omega : n+1 ≠ 0),sub_zero,Nat.factorial_succ]
    push_cast
    field_simp

variable {v η : ℝ}

/-- Move a cut through an ordered simplex. -/
lemma freeCut (he : 0 ≤ η) (g : η < v) (T x : ℝ) (j k : ℕ) :
    free v η T (k+j+1) x = ∫ y in Ioi x, simplex x j y * free v η T k y := by
  induction j generalizing k with
  | zero => simp only [free,simplex,one_mul,integrate]
  | succ j ih =>
    have h := freeLaw he g T k
    rw [show k+(j+1)+1=(k+1)+j+1 by omega,ih (k+1)]
    rw [simplex,← swap (simplexEnv h.up x j) h.env h.down h.room x x]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    simp [free,integrate,after,max_eq_right (le_of_lt (show x < y from hy))]

theorem freeDensity (he : 0 ≤ η) (g : η < v) (T x : ℝ) (n : ℕ) :
    free v η T (n+1) x =
    ∫ y in Ioi x, (y-x)^n / (Nat.factorial n : ℝ) * exp (-v*y-η*|y-T|) := by
  have h := freeCut he g T x n 0
  rw [Nat.zero_add] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [simplexEq n (le_of_lt (show x < y from hy)),free]
end
end Tangent
#print axioms Tangent.freeDensity
