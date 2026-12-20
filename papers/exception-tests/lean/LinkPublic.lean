import LinkQuestion
import LinkAnswer
import FibreAnswer

namespace ExceptionQuestion
open Finset PairBound
open scoped Classical
noncomputable section

theorem sharper : sharperSquarefree := by
  intro c hc
  refine ⟨(squarefree_answer c hc).1,?_⟩
  intro β h
  simp only [atMost,total,limited]
  exact Law.Link.same hc h

lemma sample (c L : ℕ) : sampleIn c L = ((Law.Link.hits c L).card:ℝ) := by
  unfold sampleIn slab Law.Link.hits
  apply congrArg (fun s : Finset ℕ => (s.card:ℝ))
  ext n
  simp only [mem_filter,ShiftGap.Price.Fibre.target,bad_iff]

theorem varying : varyingClass := by
  intro β h
  simp only [total,sample]
  exact Law.Link.localize h

theorem comparison : localInequality := by
  intro ε ep
  simp only [sample,allIn,slab,bad_iff]
  exact Law.Link.blocks (by linarith : (28:ℝ)/43 < 28/43+ε)

#print axioms sharper
#print axioms varying
#print axioms comparison
end
end ExceptionQuestion
