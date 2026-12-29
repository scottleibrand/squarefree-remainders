import Rigidity.CellBatches
import Rigidity.PivotAssign
import Rigidity.PivotSlice

/-! From actual cells to the estimates for all histories.
All constants in sliceSchedule are chosen before the iteration length. -/
namespace Rigidity
open Finset Module Submodule Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {F : EntropyFlag k r} {L : SplitRows k} {b τ δ D E : ℝ}
  {S B : Finset ℕ} {N : Fin (k-1) → ℕ}

variable (R : CellBands F L b τ δ D S N E)

theorem placement_exists (hb : B ⊆ S) : Nonempty (PlacementPlan R B) := by
  have ex : ∀ x y : GridMarks k B, ∃ h : PivotCode R,
      0 < (gradeArray R B).mass x → 0 < (gradeArray R B).mass y →
        representsCode R x y h := by
    intro x y
    by_cases he : 0 < (gradeArray R B).mass x ∧ 0 < (gradeArray R B).mass y
    · obtain ⟨J,h,hi,hq,hs⟩ := assign_pivots R hb x y
        (gradeArray_live R he.1) (gradeArray_live R he.2)
      exact ⟨h,fun _ _ => ⟨J,hi,hq,hs⟩⟩
    exact ⟨emptyCode R,fun hx hy => (he ⟨hx,hy⟩).elim⟩
  choose f hf using ex
  exact ⟨⟨f,hf⟩⟩

theorem band_counted (hA : 0 ≤ R.A) (hδ : 0 < δ) (ht : τ < 1)
    (hb : 0 < b) (hf : b < F.time (Fin.last r)) (hs : S ⊆ ambient D) (hn : ∀ i, 0 < N i) :
    countedGrid L (flagAlphabet F) N D δ ((↑(k-1 : ℕ):ℝ)*R.A)
      (Fintype.card (PivotLetters k)) S (sliceTest F b (flagAlphabet F) S τ E) := by
  obtain ⟨G,hg,hbox,hG⟩ := gradeMark_good R hs hδ hn
  let P (B : ↥S.powerset) := (placement_exists R (mem_powerset.mp B.property)).some
  refine ⟨G,gradeMark R,↥S.powerset,inferInstance,baselineLaw S,
    fun B => stageBatch R hA hG (mem_powerset.mp B.property) (P B),
    PivotCode R,inferInstance,pivotWidth R,pivotEmbed R,codeRate R,codeTime R,codeLabel R,
    hg,hbox,stageBatch_restrict R hA hG hs P,fun _ a => placed_subset a,
    fun _ => (exp_pos _).le,fun _ => le_rfl,?_,?_,?_⟩
  · exact fun i _ => stageBatch_cover R hA hG _ (P i)
  · intro h x _
    simp [gradeMark,GridMarkLaw.historyLabel,flagAlphabet,codeLabel,stageEntry]
  · intro h
    exact pivot_slice R h ht hf hb _ (codeLabel R h)
      (fun x _ => stageEntry_law F _ _) (fun x _ => stageEntry_rel F _ _)

theorem slices_of_bands (H : fullBands) : splitSlices := by
  intro k hk r F L b hp hb hl ht hv τ hτ hu
  refine ⟨flagAlphabet F,fun δ hd => ?_⟩
  obtain ⟨A,E,hA,h⟩ := H k hk r F L b hp hb hl ht hv τ hτ hu δ hd
  refine ⟨(↑(k-1 : ℕ):ℝ)*A,E,Fintype.card (PivotLetters k),fun α ha J => ?_⟩
  filter_upwards [h α ha J] with D hD
  obtain ⟨S,hS,hsub,hgrid⟩ := hD
  refine ⟨S,hS,hsub,fun j hj => ?_⟩
  obtain ⟨N,hn,he,hdis,hfresh,hnext,R,hR⟩ := hgrid j hj
  subst A
  exact ⟨N,hn,he,hdis,hfresh,hnext,band_counted R hA hd hu hb hl
    ((hsub j).trans (filter_subset _ _)) hn⟩

theorem patterns_of_rowFlags (h : splitSlices) : cutPatterns := by
  intro B T hc
  obtain ⟨r,F,L,hp,hf⟩ := tree_strict hc
  exact pairSchedule_of_historySchedule (rootCut_multiple hc)
    (historySchedule_of_cells (cells_of_mesh (mesh_of_slices h) _ (rootCut_multiple hc)
      r F L _ hp hf))

theorem cuts_of_bands (H : fullBands) : cutRealization :=
  realization_of_patterns (patterns_of_rowFlags (slices_of_bands H))

end
end Rigidity
