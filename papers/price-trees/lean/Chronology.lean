import SlotFee
import Rigidity.SpectralLabels

/-! Spectral labels need preserve just strict ancestry. -/
namespace Ties.Link
open Real Finset Rigidity
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {W : Rigidity.Slot k → Word}

theorem chronology (h : SpectralLabels L W) : Labeling L W := by
  have e (i j) : splitAncestor L i j ↔ earlier (W i) (W j) := by
    rw [h.ancestor,earlier_iff]
    exact and_congr_right (fun _ => not_congr h.inj.eq_iff.symm)
  exact ⟨⟨h.inj,h.closed,fun i j g => ((e i j).mpr g).1⟩,e⟩

lemma extend_view (W : Rigidity.Slot k → Word) (T U : Finset (Rigidity.Slot k)) (i)
    (m : i ∈ T) (l : List Word) (e : l.toFinset = (T.erase i ∩ U).image W) :
    (if i ∈ U then l++[W i] else l).toFinset = (T ∩ U).image W := by
  by_cases u : i ∈ U
  · have eq : T ∩ U = insert i (T.erase i ∩ U) := by
      ext j
      rcases eq_or_ne j i with rfl|z
      · simp [m,u]
      simp [z]
    rw [ite_eq_left u,List.toFinset_append,e,eq,image_insert]
    ext j; simp
  have eq : T.erase i ∩ U = T ∩ U := by
    ext j
    rcases eq_or_ne j i with rfl|z
    · simp [u]
    simp [z]
  rw [ite_eq_right u,e,eq]

#print axioms Ties.Link.chronology
end
end Ties.Link
