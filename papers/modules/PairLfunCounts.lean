import PairLfunGap

/-! A marker is a point whose characteristic polynomial divides Q.
The marked set only grows when an irreducible factor is added.
All growth occurs at the unique level of the new prime power. -/
namespace PairLfun
open Finset Polynomial
open scoped Classical
noncomputable section
variable {F K : Type*} [Field F] [Field K] {P Q : F[X]} {c b : F}
open Module

def marks (K : Type*) [Field K] [Fintype K] [Algebra F K] (Q : F[X]) :=
  univ.filter fun x : K => mark F x ∣ Q

lemma mem_marks [Algebra F K] [Fintype K] {x : K} : x ∈ marks K Q ↔ mark F x ∣ Q := by
  simp only [marks,mem_filter,mem_univ,true_and]

lemma marks_one (K : Type*) [Field K] [Algebra F K] [Fintype K] :
    marks K (1 : F[X]) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have b := natDegree_le_of_dvd (mem_marks.mp hx) one_ne_zero
  rw [mark_degree,natDegree_one] at b
  exact (not_le.mpr finrank_pos) b

lemma marks_add (K : Type*) [Field K] [Algebra F K] [Fintype K] {m : ℕ}
    (mp : P.Monic) (ip : Irreducible P) (lo : P^m ∣ Q) (hi : ¬ P^(m+1) ∣ Q) :
    (marks K (P*Q)).card = (marks K Q).card +
      if finrank F K = (m+1)*P.natDegree then P.natDegree else 0 := by
  have sub : marks K Q ⊆ marks K (P*Q) :=
    fun _ h => mem_marks.mpr (dvd_mul_of_dvd_right (mem_marks.mp h) _)
  have add := card_sdiff_add_card_eq_card sub
  rw [← add,add_comm]
  congr 1
  by_cases eq : finrank F K = (m+1)*P.natDegree
  · have new : marks K (P*Q) \ marks K Q = univ.filter (fun x : K => minpoly F x = P) := by
      ext x
      simp only [mem_sdiff,mem_marks,mem_filter,mem_univ,true_and,mark_new mp ip lo hi,eq,
        and_true]
    rw [new,ite_eq_left eq]
    apply minpoly_count mp ip
    rw [eq]
    exact dvd_mul_left ..
  have new : marks K (P*Q) \ marks K Q = ∅ := by
    ext x
    simp only [mem_sdiff,mem_marks,mark_new mp ip lo hi,eq,and_false,notMem_empty]
  rw [new,ite_eq_right eq,card_empty]

#print axioms marks_add
end
end PairLfun
