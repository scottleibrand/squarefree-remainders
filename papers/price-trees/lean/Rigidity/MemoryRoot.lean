import Rigidity.MemoryRootBridge

/-! Every relative rooted ideal inherits the full normalized root
surplus. No bottom-price perturbation or limiting tree is used. -/
namespace Rigidity
open Finset Real
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

theorem memory_root (h : SharpSeries L 1 p) (hk : 2 ≤ k) (hc : canonicalRows L)
    (u : Slot k) (B : SplitSet k) (hb : memoryIdeal L u B)
    (hs : B ⊆ memoryTree L u) (hu : u ∈ B) :
    (log 3 - 1)*p u ≤ lowerSurplus L B p := by
  let A := B ∪ exchAnc L u
  have ha : lowerIdeal L A := hb.enlarge hs
  have hsub : B ⊆ A := subset_union_left
  have he : A \ B.erase u = memoryStem L u := by
    ext i
    by_cases hi : i = u
    · subst i; simp [A,hu,memoryStem]
    simp only [A,mem_sdiff,mem_union,mem_erase,hi,
      memoryStem,mem_insert,false_or]
    have h' : i ∈ B → i ∉ exchAnc L u := fun h => memory_tree_not_anc (hs h)
    tauto
  have hh : exchSubStage L A B u := by
    refine ⟨ha,hsub,hu,?_,?_⟩
    · exact fun i e hi => memory_tree_not_anc (hs hi) (exchAnc_mem.mpr e)
    intro i hi e
    exact (mem_union.mp hi).resolve_right (memory_tree_not_anc
      (memoryTree_mem.mpr (Or.inr e)))
  have h' := memory_ancestor_gain (u:=u) h hk hc ha
    (by rw [←he]; exact sdiff_subset) (fun j hj hj' =>
      memory_stem_overlap hs (by
        by_contra hj''
        exact hj' (by rw [←he]; exact mem_sdiff.mpr ⟨hj,hj''⟩)))
  have h₁ := memory_root_relative hk hc h.cone hh hs he
  have h₂ := sum_sdiff ((erase_subset u B).trans hsub) (f:=p)
  rw [he] at h₂
  rw [lowerSurplus,lowerSurplus] at h'
  rw [lowerSurplus]
  linarith only [h₁,h₂,h',sum_erase_add B p hu]

end
end Rigidity
