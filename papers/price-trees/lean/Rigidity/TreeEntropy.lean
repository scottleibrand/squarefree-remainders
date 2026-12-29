import Rigidity.RowAssembly
import Rigidity.RowWiring

/-! Unconditional entropy theorem for every root cut. -/
namespace Rigidity
noncomputable section

theorem cut_row_assemblies : cutRowAssemblies := by
  intro B T hc
  obtain ⟨P₀⟩ := rowPaths_exists hc
  obtain ⟨P,hP⟩ := rowSort P₀
  obtain ⟨r,⟨C⟩⟩ := rowClock_exists (rootCut_multiple hc) hP
  choose p g hg he using rowContext P
  let F := clockFlag C hc.1
  refine ⟨r,F,P.L,⟨C.n,fun _ _ => Iff.rfl⟩,⟨?_⟩⟩
  refine ⟨?_,?_,rowClock_last C,rowMap P.L,rowMap_ker _,C.n,rowClock_bound C,
    fun j => rowSpace_pad P.L (C.n j),fun j => rowSpace_full P.L (rowClock_bound C j),
    C.start,C.active,p,g,hg,?_,?_,?_⟩
  · exact lt_of_lt_of_le (by unfold freezeRatio; linarith [hc.1]) (C.low _)
  · exact lt_of_le_of_lt (C.high _) (by norm_num)
  · intro i
    rw [he]
    exact C.atPath _
  · exact fun i => C.low _
  · intro j t lo ht
    have hw := rowWiring P hP (rowClock_bound C j) (hc.1.trans_le (le_max_left B t))
      (rowClock_contains C j ht lo)
    simp only [he]
    exact hw

/-- Every cutoff tree, with no upper bound on its depth or number of
stages, has a genuine law on binary columns meeting every rational
strict entropy test at the asserted frozen endpoint. -/
theorem tree_strict {B : ℝ} {T : BinaryTree} (hc : rootCut B T) :
    ∃ (r : ℕ) (F : EntropyFlag (leafCount T) r) (L : SplitRows (leafCount T)),
      prefixRows L F.V ∧ fullStrictEntropy F (freezeRatio * B) := by
  obtain ⟨r,F,L,hL,⟨C⟩⟩ := cut_row_assemblies B T hc
  obtain ⟨H,hV,_,ht⟩ := tests_of_assembly hc.1 C
  exact ⟨r,H,L,by rw [hV]; exact hL,coordinateTests_strict ht⟩

theorem tree_flags : cutFlags := by
  intro B T hc
  obtain ⟨r,F,_,_,ht⟩ := tree_strict hc
  exact ⟨r,F,ht⟩

theorem not_conjectureOne_of_splitSlices (slices : splitSlices) : ¬ conjectureOne :=
  not_conjectureOne_of_slices cut_row_assemblies slices

theorem not_conjectureOne_of_fullStrictTransfer (transfer : fullStrictTransfer) :
    ¬ conjectureOne := not_conjectureOne_of_flags tree_flags transfer

end
end Rigidity
