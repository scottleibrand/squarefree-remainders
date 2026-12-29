import Rigidity.PairCorrection
import Rigidity.FreshLaw

namespace Rigidity
open Finset Filter
open scoped Classical

theorem rescue_of_pairSchedule {k : ℕ} {b : ℝ} (hk : 2 ≤ k) (hp : pairSchedule k b) :
    finiteRescue k b := by
  obtain ⟨L,hL⟩ := hp
  intro δ hd
  obtain ⟨ρ,hr,hu,hh⟩ := hL δ hd
  refine ⟨ρ,hr,hu,fun J => ?_⟩
  filter_upwards [hh J] with D hD
  obtain ⟨S,hS,hsub,hs⟩ := hD
  refine ⟨S,hS,fun j hj => ?_⟩
  obtain ⟨W,G,hdis,hW,hg,hpatt⟩ := hs j hj
  refine ⟨fun A => G (A ∩ S j),hg,?_⟩
  let E (B : Finset ℕ) := ¬ treeEvent k b D B ∧ G B
  have ha (i) : S i ⊆ ambient D := (hsub i).trans (filter_subset _ _)
  refine fresh_trial (ha j) (hW.trans (ha _)) hdis E _ ?_
  intro B hb he
  obtain ⟨P,w,hw,_,hc,hP⟩ := hpatt B hb he.2
  refine ⟨P,hw,hc.trans ?_,?_⟩
  · simpa using (sum_le_sum (s := P) (f := fun _ => w)
      (g := atomWeight W) (fun R hR => (hP R hR).1))
  intro A _ hab hmem
  refine ⟨by simpa [miss,hab] using he.1, ?_⟩
  have hw' := mem_powerset.mp (hw hmem)
  have hq := equalSums_of_pairs hk (Disjoint.mono hb hw' hdis) (hP _ hmem).2
  intro hn
  apply hn
  refine equalSums_mono le_rfl ?_ hq
  intro n hn'
  have haux : n ∈ A ∩ S (j+1) := by
    rcases mem_union.mp hn' with h|h
    · rw [← hab] at h
      exact mem_inter.mpr ⟨(mem_inter.mp h).1,hS (Nat.le_succ j) (mem_inter.mp h).2⟩
    · exact mem_inter.mpr ⟨(mem_inter.mp h).1,hW (mem_inter.mp h).2⟩
  exact mem_filter.mpr ⟨haux,(mem_filter.mp (hsub _ (mem_inter.mp haux).2)).2⟩

theorem realization_of_patterns (h : cutPatterns) : cutRealization := by
  intro B T hc
  have hk : 2 ≤ leafCount T := by
    have hp (t : BinaryTree) : 1 ≤ leafCount t := by
      induction t with
      | leaf => exact le_rfl
      | fork l r hl hr => rw [leafCount]; omega
    cases T with
    | leaf => exact False.elim (hc.2.2.not_ge hc.2.1)
    | fork l r => simpa only [leafCount] using Nat.add_le_add (hp l) (hp r)
  have hb := hc.1
  have hu := hc.2.1
  exact ⟨by unfold freezeRatio; positivity, by unfold freezeRatio; linarith,
    rescue_tendsto (rescue_of_pairSchedule hk (h B T hc))⟩

theorem not_conjectureOne_of_patterns (h : cutPatterns) : ¬ conjectureOne :=
  not_conjectureOne_of_cuts (realization_of_patterns h)

end Rigidity
