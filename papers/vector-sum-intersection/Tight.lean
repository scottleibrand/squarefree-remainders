import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Extremal examples with d+1 coordinates. For each nonnegative vector y
whose total is M, require that some coordinate exceed y. This is an ordinary
threshold row with demands y+1. A strict subset lowers the required cost. -/
namespace Tight
open Finset
variable {H : Type} [Fintype H]

theorem blocks (M : ℕ) (x : H → ℕ) (h : ∑ i, x i ≤ M) (k : H) :
    ∃ y : H → ℕ, (∑ i, y i) = M ∧ ∀ i, x i < y i + 1 := by
  classical
  refine ⟨fun i => x i + (if i = k then M - ∑ j, x j else 0),?_,?_⟩
  · rw [sum_add_distrib]
    simp
    omega
  · intro i
    exact Nat.lt_succ_of_le (Nat.le_add_right _ _)

theorem wins (M : ℕ) (x : H → ℕ) (h : M < ∑ i, x i)
    (y : H → ℕ) (eq : ∑ i, y i = M) : ∃ i, y i + 1 ≤ x i := by
  by_contra! no
  have a : ∑ i, x i ≤ ∑ i, y i := sum_le_sum fun i _ => by have := no i; omega
  omega

theorem privatePlan (M : ℕ) (x y : H → ℕ) (a : ∑ i, x i = M)
    (b : ∑ i, y i = M) (ne : x ≠ y) : ∃ i, y i + 1 ≤ x i := by
  by_contra! no
  have le (i : H) : x i ≤ y i := by have := no i; omega
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have lt : ∑ i, x i < ∑ i, y i :=
    sum_lt_sum (fun i _ => le i) ⟨i,mem_univ _,lt_of_le_of_ne (le i) hi⟩
  omega

/-- The first d coordinates encode independent digits. The last absorbs slack. -/
theorem lower (d q M : ℕ) (big : d*q ≤ M)
    (R : Finset (Option (Fin d) → ℕ))
    (valid : ∀ y ∈ R, ∑ i, y i = M)
    (cert : ∀ x : Option (Fin d) → ℕ, (∀ y ∈ R, ∃ i, y i + 1 ≤ x i) → M < ∑ i, x i) :
    (q+1)^d ≤ R.card := by
  classical
  let f : (Fin d → Fin (q+1)) → Option (Fin d) → ℕ :=
    fun z j => match j with
      | some i => (z i).val
      | none => M - ∑ i, (z i).val
  have inj : Function.Injective f := by
    intro x y h
    funext i
    exact Fin.ext (congrFun h (some i))
  have sub : univ.image f ⊆ R := by
    intro a ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    have small : ∑ i, (z i).val ≤ ∑ _i : Fin d, q :=
      sum_le_sum fun i _ => Nat.le_of_lt_succ (z i).isLt
    simp at small
    have tot : ∑ i, f z i = M := by
      rw [Fintype.sum_option]
      simp only [f]
      omega
    by_contra h
    have lt := cert (f z) fun y hy => privatePlan M (f z) y tot (valid y hy)
      (by intro e; exact h (e.symm ▸ hy))
    omega
  have bound := card_le_card sub
  rw [card_image_of_injective _ inj, card_univ] at bound
  simpa [Fintype.card_fun] using bound
end Tight
