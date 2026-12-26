import PlusOdd
import JointScale

namespace PlusRow
open Representation JointCounts PowerCounts Real
open scoped Classical
noncomputable section
variable {η : ℝ}

def both (K : ℕ) (η : ℝ) (n : ℕ) := ∃ k ≥ K, k+K ≤ Nat.log 2 n ∧
    (admissible k n = 0 ∨ η < |proportion k n - 8/π^2|)

theorem all (ep : 0 < η) : ∃ K : ℕ, 1 < K ∧ negligible (both K η) := by
  obtain ⟨J,jp,few⟩ := two_sides ep
  refine ⟨J+2,by omega,pullback (N:=0) few few ?_⟩
  rintro n np _ ⟨k,lo,hi,err⟩
  let d := AllMultipleQuestion.dimension k n
  have hd : d ≤ k ∧ k ≤ d+1 := by unfold d AllMultipleQuestion.dimension;split <;> omega
  have e := (lengths np).2.2
  have od := (cases_core np).1
  suffices badOdd J η (core n) by
    by_cases div : 4 ∣ n
    · exact Or.inr ⟨div,this⟩
    exact Or.inl ⟨div,this⟩
  refine ⟨od,d,by omega,by omega,?_⟩
  intro h
  obtain ⟨w,v⟩ := reduced_counts np (show 0 < k by omega)
  unfold proportion at err
  rw [w,v] at err
  exact err.elim h.1.ne' h.2.not_gt

def profileError (K J : ℕ) (η : ℝ) (n : ℕ) :=
  ∃ k ≥ K, k+J ≤ Nat.log 2 n ∧ misses η k n

theorem profiles : ∃ K : ℕ, 1 < K ∧ ∀ η : ℝ, 0 < η →
    ∃ J : ℕ, 0 < J ∧ negligible (profileError K J η) := by
  obtain ⟨K,kp,_,ok⟩ := distribution
  refine ⟨K,kp,?_⟩
  intro η ep
  obtain ⟨J,jp,b⟩ := all (show 0 < η/2 by positivity)
  obtain ⟨L,_,good⟩ := PowerCounts.many (η/2) (by positivity)
  have a : ∀ k ≥ K, negligible (misses η k) :=
    fun k hk => fixed (by omega) ep (ok k hk _ (by positivity))
  refine ⟨J,by omega,PowerCounts.combine (N:=1) (finite_family a (max J L)) b ?_⟩
  rintro n np ⟨k,hk,le,err⟩
  by_cases small : k < max J L
  · exact Or.inl ⟨k,hk,small,err⟩
  refine Or.inr ⟨k,by omega,le,?_⟩
  rcases err with z|e
  · exact Or.inl z
  right
  by_contra! tiny
  have u := (good k (by omega)).1 n np
  rw [abs_sub_comm] at u
  exact e.not_ge ((abs_sub_le _ _ _).trans ((add_le_add tiny u).trans (by linarith)))

#print axioms all
#print axioms profiles
end
end PlusRow
