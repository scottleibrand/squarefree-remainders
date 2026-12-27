import SplitSpecial
import PairEndWeights
import ProbeLower
import FibreAnswer

/-! The positive branch is a corollary of the existing simultaneous
threshold theorem. Only n=1 needs a separate allowance. -/
namespace ShiftGap.Price.Shortlist
open Finset Real Filter Envelope PairBound Law.Far Protected.Moment
open scoped Classical
noncomputable section

theorem positive_bound (pos : 0 < θ) :
    ExceptionQuestion.atMost ExceptionQuestion.E (5/8) := by
  let a := θ/2
  have ap : 0 < a := half_pos pos
  have lift {n : ℕ} (h : ProbeStatement.fails n) : SlopeStatement.deficit a n := by
    obtain ⟨odd,k,lo,hi,none⟩ := h
    exact ⟨odd,k,lo,hi,by simpa [JointStatement.fraction,none] using ap⟩
  intro γ gt
  obtain ⟨C,cp,h⟩ := PairEnd.simultaneous a (half_lt_self pos) γ gt
  refine ⟨C+1,by positivity,?_⟩
  intro X xp
  have b : ProbeStatement.A X ≤ Probe.total (SlopeStatement.deficit a) X := by
    unfold ProbeStatement.A Probe.total
    exact Nat.cast_le.mpr (card_le_card (fun _ hn =>
      mem_filter.mpr ⟨(mem_filter.mp hn).1,lift (mem_filter.mp hn).2⟩))
  have u := one_le_rpow (Nat.one_le_cast.mpr xp : (1:ℝ) ≤ X) (by linarith : 0 ≤ γ)
  linarith only [Probe.original X,b,h X xp,u]

theorem count_gap_sharp (cheap : LowCost) :
    (0 < θ ∧ ∀ β : ℝ, 5/8 < β → globalCount failure β) ∨
    (θ = 0 ∧ ∀ δ ε : ℝ, 0 < δ → 0 < ε → ε < 1 → ∀ᶠ X : ℕ in atTop,
      ∀ b r : ℕ, b+r ≤ X → (X:ℝ)^δ ≤ r →
       (r:ℝ)^(1-ε) ≤ (((Ioc b (b+r)).filter failure).card:ℝ)) := by
  rcases Envelope.nonneg.eq_or_lt with e|p
  · exact Or.inr ⟨e.symm,fun _ _ => local_many_of_cost cheap e.symm⟩
  exact Or.inl ⟨p,fun β h => (ExceptionQuestion.total β).mp (positive_bound p β h)⟩

theorem gap_special (u : FiniteTotal exceptionalCount) :
    (0 < θ ∧ ∀ β : ℝ, 5/8 < β → globalCount failure β) ∨
    (θ = 0 ∧ ∀ δ ε : ℝ, 0 < δ → 0 < ε → ε < 1 → ∀ᶠ X : ℕ in atTop,
      ∀ b r : ℕ, b+r ≤ X → (X:ℝ)^δ ≤ r →
       (r:ℝ)^(1-ε) ≤ (((Ioc b (b+r)).filter failure).card:ℝ)) :=
  count_gap_sharp (low_cost_tail (special_control u))

#print axioms positive_bound
#print axioms count_gap_sharp
#print axioms gap_special
end
end ShiftGap.Price.Shortlist
