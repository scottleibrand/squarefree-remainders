import FullStatement
import CoverGreedy

/-! Bounded finite sums of the nonnegative reciprocal orders mean that
all finite lists beyond a common cutoff have arbitrarily small cost. -/
namespace FullScreen
open Finset Real ShiftGap ShiftGap.Rankin FullStatement
open scoped Classical
noncomputable section

lemma tails (mass : finiteMass) {η : ℝ} (ep : 0 < η) (A : ℕ) :
    ∃ B ≥ A, tailBound B η := by
  let values : Set ℝ := {u | ∃ s, Envelope.Good s ∧ ∑ p ∈ s, density p = u}
  have non : values.Nonempty := ⟨0,∅,by simp [Envelope.Good],by simp⟩
  have up : BddAbove values := by
    obtain ⟨C,m⟩ := mass
    refine ⟨C,?_⟩
    rintro _ ⟨s,pr,rfl⟩
    exact m s pr
  obtain ⟨u,⟨s,pr,e⟩,best⟩ := exists_lt_of_lt_csSup non
    (show sSup values-η < sSup values from sub_lt_self _ ep)
  refine ⟨max A (s.sup id),le_max_left ..,fun t good gt => ?_⟩
  have dis : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro p m l
    have f : p ≤ s.sup id := le_sup (f:=id) m
    exact (gt p l).not_ge (f.trans (le_max_right ..))
  have valid : Envelope.Good (s ∪ t) := by
    intro p m
    exact (mem_union.mp m).elim (pr p) (good p)
  have high := le_csSup up (show (∑ p ∈ s ∪ t, density p) ∈ values from ⟨s ∪ t,valid,rfl⟩)
  rw [sum_union dis,e] at high
  linarith only [best,high]

lemma mass_of_gap (gap : 0 < Envelope.θ) : finiteMass := by
  refine ⟨1/Envelope.θ,fun s hs => (le_div_iff₀' gap).mpr ?_⟩
  exact Envelope.mass_bound hs

#print axioms tails
#print axioms mass_of_gap
end
end FullScreen
