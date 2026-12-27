import DigitWalsh
import Mathlib.Algebra.Order.Chebyshev

/-! Two pointwise comparison polynomials for an arbitrary union.
The coefficients c are its class indicators and t marks the absence of an earlier hit. -/
namespace DigitCost
open Finset
noncomputable section
variable {I : Type} (T : Finset I) (c t p : I → ℝ) (F P ε : ℝ)

def firstSum := ∑ i ∈ T, c i * (1-p i)
def minor (a : ℝ) := 2*a - a^2
def major := (1+ε)*P^2 + (1+1/ε)*∑ i ∈ T, c i * (1-P)^2

lemma firstIdentity (hit : F = ∑ i ∈ T, c i * t i) :
    F - firstSum T c p = ∑ i ∈ T, c i * (p i - (1-t i)) := by
  rw [hit,firstSum,← sum_sub_distrib]
  apply sum_congr rfl
  intros
  ring

theorem minor_identity (bit : F = 0 ∨ F = 1)
    (zero : F = 0 → ∀ i ∈ T, c i = 0) (hit : F = ∑ i ∈ T, c i * t i) :
    F - minor (firstSum T c p) = (∑ i ∈ T, c i * (p i - (1-t i)))^2 := by
  rw [← firstIdentity T c t p F hit,minor]
  rcases bit with hf|hf
  · have e : firstSum T c p = 0 := sum_eq_zero fun i h => by rw [zero hf i h,zero_mul]
    rw [hf,e]
    ring
  · rw [hf]
    ring

theorem minor_le (bit : F = 0 ∨ F = 1)
    (zero : F = 0 → ∀ i ∈ T, c i = 0) (hit : F = ∑ i ∈ T, c i * t i) :
    minor (firstSum T c p) ≤ F :=
  sub_nonneg.mp ((minor_identity T c t p F bit zero hit).symm ▸ sq_nonneg _)

theorem major_ge (bit : F = 0 ∨ F = 1)
    (pos : ∀ i ∈ T, 0 ≤ c i) (hit : F = 1 → ∃ i ∈ T, c i = 1) (ep : 0 < ε) :
    F ≤ major T c P ε := by
  have h i (hi : i ∈ T) := mul_nonneg (pos i hi) (sq_nonneg (1-P))
  unfold major
  rcases bit with hf|hf
  · rw [hf]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (sum_nonneg h))
  · obtain ⟨i,hi,ci⟩ := hit hf
    have a := single_le_sum h hi
    rw [ci,one_mul] at a
    rw [hf]
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left a
      (by positivity : 0 ≤ 1+1/ε)))
    field_simp
    nlinarith [sq_nonneg ((1+ε)*P-1)]

#print axioms minor_le
#print axioms major_ge
end
end DigitCost
