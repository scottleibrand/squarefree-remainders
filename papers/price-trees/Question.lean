import NoTies

/-!
Specification check for the last paragraph of Yoon I, §7.9.
The statement uses the original space, shift, objective and stationarity
condition. A competitor is optimal when it beats every other stationary
pair. In the excluded representation even ancestry may be forgotten.
-/

open MeasureTheory Rigidity
open scoped Ties.Link

namespace Question

/-- Optimal pairs exist. For every such pair, almost surely all prices are
different and no representative from any preassigned countable collection
can be obtained even by an arbitrary relabelling of the vertices. -/
theorem answer :
    (∃ P : StationaryLaw priceChild,
      ∀ Q : StationaryLaw priceChild, Q.ratio priceRatio ≤ P.ratio priceRatio) ∧
    ∀ P : StationaryLaw priceChild,
      (∀ Q : StationaryLaw priceChild, Q.ratio priceRatio ≤ P.ratio priceRatio) →
      ∀ A : Set PriceSpace, A.Countable →
        ∀ᵐ x ∂P.ν, Function.Injective (priceAt x.val) ∧
          ∀ y ∈ A, ¬ ∃ e : Equiv.Perm (List Bool),
            ∀ w, priceAt x.val w = priceAt y.val (e w) := by
  obtain ⟨z, _, _, _, best, consequence⟩ := Ties.Link.strong_answer
  obtain ⟨P₀, hp⟩ := best.1
  constructor
  · refine ⟨P₀, fun Q => ?_⟩
    exact (best.2 ⟨Q, rfl⟩).trans_eq hp.symm
  intro P high A countable
  have eq := le_antisymm (best.2 ⟨P, rfl⟩) (hp.symm.trans_le (high P₀))
  obtain ⟨distinct, avoids⟩ := consequence P eq
  filter_upwards [distinct, avoids A countable] with x d f
  refine ⟨d, fun y hy => ?_⟩
  rintro ⟨e, h⟩
  apply (f y hy).1
  ext t
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨e w, (h w).symm⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := e.surjective w
    exact ⟨v, h v⟩

#print axioms Question.answer

end Question
