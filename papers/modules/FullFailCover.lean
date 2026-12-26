import FullStatement
import CoverGreedy

/-! Large reciprocal-order sums force a cover on the large primes alone.
The greedy step may choose new residues freely. We impose all the
prescribed small-prime residues separately, after the cover is built. -/
namespace FullScreen
open Finset ShiftGap ShiftGap.Rankin ShiftGap.Envelope
open scoped Classical
noncomputable section
variable {s t : Finset ℕ} {τ : ℝ}

private lemma density_nn (p : ℕ) : 0 ≤ density p := by
  unfold density
  positivity

/-- Each new prime costs at least τ times its density in surviving
fraction while this fraction is at least τ. Below τ it can only fall. -/
lemma sweep (hs : Good s) (ht : Good t) (dis : Disjoint s t) (n : ℕ)
    (tp : 0 < τ) (mass : fraction s n < τ * (1 + ∑ q ∈ t, density q)) :
    ∃ m, fraction (s ∪ t) m < τ := by
  induction t using Finset.induction_on generalizing s n with
  | empty => exact ⟨n,by simpa using mass⟩
  | @insert p t ne ih =>
    have hp := ht p (mem_insert_self ..)
    have ns : p ∉ s := fun h => disjoint_left.mp dis h (mem_insert_self ..)
    obtain ⟨m,better⟩ := improve hs hp ns n
    have good : Good (insert p s) := by
      intro q hq
      rcases mem_insert.mp hq with rfl|old
      · exact hp
      exact hs q old
    have nd : Disjoint (insert p s) t := by
      rw [disjoint_left]
      intro q hq hit
      rcases mem_insert.mp hq with rfl|old
      · exact ne hit
      exact disjoint_left.mp dis old (mem_insert_of_mem hit)
    have less : fraction (insert p s) m < τ * (1 + ∑ q ∈ t, density q) := by
      rcases lt_or_ge (fraction s n) τ with low|high
      · have rest := sum_nonneg (s:=t) (fun q _ => density_nn q)
        linarith only [better,low,mul_nonneg (frac_nn s n) (density_nn p),mul_nonneg tp.le rest]
      rw [sum_insert ne] at mass
      linarith only [mass,better,mul_le_mul_of_nonneg_right high (density_nn p)]
    rw [union_insert,← insert_union]
    exact ih good (fun q hq => ht q (mem_insert_of_mem hq)) nd m less

/-- The unbounded sum hypothesis still holds outside any finite set. -/
lemma arbitrarily_large (unb : ¬FullStatement.finiteMass) (s : Finset ℕ) (u : ℝ) :
    ∃ t, Good t ∧ Disjoint s t ∧ u < ∑ p ∈ t, density p := by
  by_contra fail
  apply unb
  refine ⟨u + ∑ p ∈ s, density p,fun t ht => ?_⟩
  have dis : Disjoint s (t \ s) := disjoint_left.mpr fun _ e i => (mem_sdiff.mp i).2 e
  have rest : ∑ p ∈ t \ s, density p ≤ u := le_of_not_gt fun h =>
    fail ⟨t \ s,fun p hp => ht p (mem_sdiff.mp hp).1,dis,h⟩
  have sub : t ⊆ (t \ s) ∪ s := by
    intro p hp
    by_cases mem : p ∈ s
    · exact mem_union_right _ mem
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,mem⟩)
  refine (sum_le_sum_of_subset_of_nonneg (f:=density) sub (fun p _ _ => density_nn p)).trans ?_
  rw [sum_union dis.symm]
  exact add_le_add_left rest _

theorem outside (unb : ¬FullStatement.finiteMass) (s : Finset ℕ) (tp : 0 < τ) :
    ∃ t m, Good t ∧ Disjoint s t ∧ fraction t m < τ := by
  obtain ⟨t,ht,dis,big⟩ := arbitrarily_large unb s (1/τ)
  have start : Good ∅ := by simp [Good]
  obtain ⟨m,h⟩ := sweep start ht (by simp) 0 tp
    ((frac_le start 0).trans_lt (by linarith only [(div_lt_iff₀ tp).mp big,tp]))
  rw [empty_union] at h
  exact ⟨t,m,ht,dis,h⟩

#print axioms outside

end
end FullScreen
