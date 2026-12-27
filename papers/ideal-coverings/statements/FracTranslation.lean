import FracModel

namespace Protected.IdealBound
open Finset Real Fractional Ideal
open scoped Classical
noncomputable section
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Infinite R] [Ring.HasFiniteQuotients R]
variable {S : Finset ℕ} {I : ℕ → Ideal R} {J : Ideal R} [Fintype (R ⧸ J)]
variable (T : Chart S I) (r : ℕ → R) (h : ∀ i ∈ S, J ≤ I i) (b : R ⧸ J)

namespace Chart

/-- For each vector of local samples one common translation works for all rows,
and still works if we add an arbitrary common shift. -/
theorem translate (x : Point) :
    ∃ t : R ⧸ J, ∀ b : R ⧸ J,
      (T.model r h b).earlier T.m x ↔ escape S I r (t+b) := by
  obtain ⟨z,hz⟩ := T.lift (fun p => rep (decode (R ⧸ J) (x p)))
  refine ⟨Ideal.Quotient.mk J z,?_⟩
  intro b
  have one (i : ℕ) (hi : i ∈ S) : watch (T.model r h b).a (range T.m) i x ↔
      rep (Ideal.Quotient.mk J z + b) - r i ∈ I i := by
    rw [T.all_parts hi]
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    have eq := reduce ((h i hi).trans (T.part hi (mem_range.mp hp))) (Ideal.Quotient.mk J z + b)
    rw [map_add,Ideal.Quotient.factor_mk,reduce,hz i hi p hp] at eq
    change rep (decode (R ⧸ J) (x p)) + rep b - r i ∈ T.P p ^ T.d i p ↔ _
    rw [← Ideal.Quotient.eq,← Ideal.Quotient.eq,map_add,eq]
  constructor
  · intro e i hi loss
    exact e i hi (T.assigned i hi).1 ((one i hi).mpr loss)
  intro e i hi _ loss
  exact e i hi ((one i hi).mp loss)

theorem average (x : Point) :
    (∑ b : R ⧸ J, flag ((T.model r h b).earlier T.m x)) =
      ∑ b : R ⧸ J, flag (escape S I r b) := by
  obtain ⟨t,ht⟩ := T.translate r h x
  exact Fintype.sum_equiv (Equiv.addLeft t) _ _ fun b => congrArg flag (propext (ht b))

#print axioms average
end Chart
end
end Protected.IdealBound
