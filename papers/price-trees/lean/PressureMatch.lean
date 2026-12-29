import NumberedUpdate
import Rigidity.ExchSub
import Rigidity.LowerOrderValue

/-! Every nonempty ancestral test has the same surplus in the two
representations. This uses the prior maximum-entropy theorem and the
prior Bellman step for an individual split. -/
namespace Ties.Link
open Finset Real Rigidity
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {W : Rigidity.Slot k → Word}
  {p : Word → ℝ} {A T : SplitSet k} {τ : Equiv.Perm (Rigidity.Slot k)}

lemma schedule_match (hk : 2 ≤ k) (h : SpectralLabels L W)
    (hp : lowerCone L (fun i => p (W i))) (ha : lowerIdeal L A)
    (ho : ∀ i j, p (W i) < p (W j) → τ i < τ j) (ht : exchPrefix τ T) :
    ∃ l, Sorted p l ∧ l.toFinset = (T ∩ A).image W ∧
      exchState L (fun i => p (W i)) τ A T (fee W (sweep p 0 0 l)) := by
  have anc := hp.ord ho
  have y := chronology h
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with z|v
    · subst T
      refine ⟨[],⟨by simp,by simp⟩,by simp,?_⟩
      have b : fee W (sweep p 0 0 []) = 0 := by funext i; simp [fee]
      rw [b]
      exact exchState.zero lowerOrderMax_proof hk h.canonical hp ha ho
    obtain ⟨u,hu,m⟩ := T.exists_max_image τ v
    obtain ⟨ht',hu'⟩ := ht.erase hu m
    obtain ⟨l,g,e,f⟩ := ih _ (erase_ssubset hu) ht'
    have step := exchState.sweep (C:=fun _ => fee W (sweep p 0 0 l)) f exchOneStep_proof
      hk h.canonical hp ha anc ht' (notMem_erase _ _) hu'
    rw [insert_erase hu,exchSweep] at step
    refine ⟨if u ∈ A then l++[W u] else l,?_,extend_view W T A u hu l e,?_⟩
    · by_cases b : u ∈ A
      · rw [ite_eq_left b]
        refine extend_sorted y g (fun z => (notMem_erase _ _) (mem_inter.mp z).1) e ?_
        intro i x
        exact le_of_not_gt fun w => (ho _ _ w).not_ge (m i (mem_of_mem_erase (mem_inter.mp x).1))
      rwa [ite_eq_right b]
    by_cases b : u ∈ A
    · rw [ite_eq_left b,numbered_update y] at step
      rw [ite_eq_left b,sweep_append,sweep_cons,sweep_nil]
      exact step
    rw [ite_eq_right b] at step
    rwa [ite_eq_right b]

theorem pressure_match (hk : 2 ≤ k) (h : SpectralLabels L W)
    (H : Growth p) (hp : lowerCone L (fun i => p (W i))) (ha : lowerIdeal L A) :
    lowerSurplus L A (fun i => p (W i)) = cost p (A.image W) := by
  obtain ⟨τ,ho⟩ := hp.sorted
  obtain ⟨l,g,e,f⟩ := schedule_match hk h hp ha ho
    (T:=univ) (fun _ _ _ _ => mem_univ _)
  rw [univ_inter] at e
  rw [lowerSurplus,f.last]
  simp only [exchBase,load_formula (chronology h)]
  exact end_total (chronology h) H g e

#print axioms Ties.Link.pressure_match
end
end Ties.Link
