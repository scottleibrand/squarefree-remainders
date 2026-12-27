import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The ordinary Walsh basis on a finite Boolean cube. Normalizations
are explicit. The digit table construction uses only equality of prefixes. -/
namespace DigitCost
open Finset
noncomputable section
variable {I : Type} [DecidableEq I]

def sgn (x : Finset I) (i : I) : ℝ := if i ∈ x then -1 else 1
def walsh (s x : Finset I) : ℝ := ∏ i ∈ s, sgn x i
def same (D x y : Finset I) : ℝ := if x ∩ D = y ∩ D then 1 else 0

lemma walsh_comm (s x : Finset I) : walsh s x = walsh x s := by
  have h (a b : Finset I) : walsh a b = ∏ _i ∈ a ∩ b, (-1:ℝ) := by
    unfold walsh sgn
    rw [← prod_filter]
    congr 1
  rw [h,h,inter_comm]

theorem walsh_prefix (D x y : Finset I) :
    ∑ s ∈ D.powerset, walsh s x * walsh s y = 2^D.card * same D x y := by
  unfold walsh
  simp_rw [← prod_mul_distrib]
  rw [← prod_one_add]
  unfold same
  split
  next h =>
    rw [mul_one]
    convert (prod_const (s:=D) (b:=(2:ℝ))) using 1
    refine prod_congr rfl fun i hi => ?_
    have he : i ∈ x ↔ i ∈ y := by
      simpa [hi] using (show i ∈ x ∩ D ↔ i ∈ y ∩ D by rw [h])
    by_cases e : i ∈ x
    · norm_num [sgn,e,he.mp e]
    · norm_num [sgn,e,mt he.mpr e]
  next h =>
    rw [mul_zero]
    have n : ¬ ∀ i, i ∈ x ∩ D ↔ i ∈ y ∩ D := fun z => h (Finset.ext z)
    obtain ⟨i,hi⟩ := not_forall.mp n
    have d : i ∈ D := by
      by_contra u
      simp [u] at hi
    apply prod_eq_zero d
    by_cases a : i ∈ x <;> by_cases b : i ∈ y <;> simp [d,a,b,sgn] at hi ⊢

variable {U R S : Finset I}

lemma orthogonal (sr : R ⊆ U) (ss : S ⊆ U) :
    ∑ b ∈ U.powerset, walsh R b * walsh S b =
      (if S = R then (2:ℝ)^U.card else 0) := by
  simp_rw [walsh_comm R,walsh_comm S]
  rw [walsh_prefix, same,inter_eq_left.mpr sr, inter_eq_left.mpr ss]
  by_cases e : R = S <;> simp [e,eq_comm]

def coeff (U R : Finset I) (f : Finset I → ℝ) : ℝ :=
  (∑ x ∈ U.powerset, f x * walsh R x) / 2^U.card

lemma prefix_expansion (D x y : Finset I) :
    same D x y = ∑ s ∈ D.powerset, (1/(2:ℝ)^D.card) * (walsh s x * walsh s y) := by
  rw [← mul_sum,walsh_prefix,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]

#print axioms prefix_expansion
end
end DigitCost
