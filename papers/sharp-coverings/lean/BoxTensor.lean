import BoxDigit
import Mathlib.Data.Finset.Prod

namespace Protected
open Finset
noncomputable section

/-- An injection to the grid suffices. The unused grid cells have nonnegative prices. -/
lemma tensor {I R J : Type} [DecidableEq I] [DecidableEq J]
    (P : Finset I) (U : Finset R) (V : Finset J) (a : R → I → J) (f : I → J → ℝ)
    (nn : ∀ i ∈ P, ∀ j ∈ V, 0 ≤ f i j) (hit : ∀ x ∈ U, ∀ i ∈ P, a x i ∈ V)
    (inj : ∀ x ∈ U, ∀ y ∈ U, (∀ i ∈ P, a x i = a y i) → x = y) :
    (∑ x ∈ U, ∏ i ∈ P, f i (a x i)) ≤ ∏ i ∈ P, ∑ j ∈ V, f i j := by
  induction P using Finset.induction_on generalizing U with
  | empty =>
    have : U.card ≤ 1 := card_le_one.mpr (fun x hx y hy =>
      inj x hx y hy (fun _ hi => (notMem_empty _ hi).elim))
    simpa using this
  | @insert p P hp ih =>
    rw [prod_insert hp,sum_mul,← sum_fiberwise_of_maps_to
      (g := fun x => a x p) (fun x hx => hit x hx p (mem_insert_self ..))]
    refine sum_le_sum fun j hj => ?_
    let S := U.filter (fun x => a x p = j)
    have eq (x : R) (hx : x ∈ S) :
        (∏ i ∈ insert p P, f i (a x i)) = f p j * ∏ i ∈ P, f i (a x i) := by
      rw [prod_insert hp,(mem_filter.mp hx).2]
    rw [sum_congr rfl eq,←mul_sum]
    apply mul_le_mul_of_nonneg_left _ (nn p (mem_insert_self ..) j hj)
    refine ih S (fun i hi => nn i (mem_insert_of_mem hi))
      (fun x hx i hi => hit x (mem_filter.mp hx).1 i (mem_insert_of_mem hi)) ?_
    intro x hx y hy h
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
    obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
    apply inj x hx1 y hy1
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hx2.trans hy2.symm
    exact h i hi

#print axioms tensor
end
end Protected
