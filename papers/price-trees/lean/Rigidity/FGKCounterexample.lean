import Rigidity.BandTransfer
import Rigidity.WholeBands

/-! The original closed-window threshold, over the entire sequence k ≥ 2.
The transfer needs a split-row basis. No general flag transfer is invoked. -/
namespace Rigidity
open Filter

theorem tree_transfer {k : ℕ} (hk : 2 ≤ k) {r : ℕ} (F : EntropyFlag k r)
    (L : SplitRows k) {b : ℝ} (hp : prefixRows L F.V) (hf : fullStrictEntropy F b) :
    treeGood k b := by
  have cells := cells_of_mesh (mesh_of_slices (slices_of_bands fullBands_proof))
    k hk r F L b hp hf
  have sched := pairSchedule_of_historySchedule hk (historySchedule_of_cells cells)
  exact ⟨hf.1.1, hf.1.2.1.trans_le (F.timeRange _).2,
    rescue_tendsto (rescue_of_pairSchedule hk sched)⟩

theorem cut_realization : cutRealization := by
  intro B T hc
  obtain ⟨r,F,L,hp,hf⟩ := tree_strict hc
  exact tree_transfer (rootCut_multiple hc) F L hp hf

theorem beta_lower {k : ℕ} (hk : 2 ≤ k) :
    (1751/40000:ℝ) * (k:ℝ)^(-(76/27:ℝ)) ≤ beta k :=
  beta_of_cuts cut_realization hk

theorem beta_regular {k : ℕ} (hk : 2 ≤ k) : 0 < beta k ∧ beta k < 1 :=
  beta_regular_of_cuts cut_realization hk

theorem zeta_lower : ((27/76:ℝ) : EReal) ≤ zetaMinus ∧ zetaMinus ≤ zetaPlus := by
  obtain ⟨h0,hu⟩ := zeta_bounds_of_cuts cut_realization
  refine ⟨?_,hu⟩
  by_contra! h
  obtain ⟨z,hl,hr⟩ := exists_between h
  have hpos := h0.trans_lt hl
  lift z to ℝ using ⟨hr.ne_top,hpos.ne_bot⟩
  rw [EReal.coe_lt_coe_iff] at hr hpos
  apply hl.not_ge
  apply zetaMinus_of_power (a := 76/27) (C := 1751/40000) (by norm_num)
    (by linarith) (by linarith)
  exact (eventually_ge_atTop (2:ℕ)).mono fun _ hk => beta_lower hk

theorem fgk_gap : ∃! x : ℝ, rootEquation x ∧ etaFGK x < 0.354 ∧
    ((27/76:ℝ) : EReal) ≤ zetaMinus ∧ zetaMinus ≤ zetaPlus := by
  obtain ⟨x,hx,hu⟩ := fgk_root_existsUnique
  exact ⟨x,⟨hx,eta_lt_354 hx,zeta_lower⟩,fun y hy => hu y hy.1⟩

theorem not_conjectureOne : ¬ conjectureOne := by
  rintro ⟨x,hx,_,he⟩
  obtain ⟨y,⟨hy,hl,hu,_⟩,_⟩ := fgk_gap
  rw [he,fgk_root_existsUnique.unique hx hy,EReal.coe_le_coe_iff] at hu
  linarith

end Rigidity
