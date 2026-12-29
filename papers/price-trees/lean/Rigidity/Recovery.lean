import Rigidity.Comparison
import Rigidity.GradeFlag
import Rigidity.GradeChain
import Rigidity.ConvRecovery
import Rigidity.BottomProof

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

theorem program_strict (hk : 2 ≤ k) {L : SplitRows k} {w : Fin k → ℝ} {b u : ℝ}
    (hc : canonicalRows L) (h : splitProgram L w b) (hu : 0 < u) (hlt : u < b) :
    u ∈ strictSplitEndpoints k := by
  obtain ⟨z,_,hs,_,hd⟩ := delay_of_program hk hc h hu hlt
  obtain ⟨_,G,e,hg,h0,he,hw,ht⟩ := grade_from_delay hk hc hu hs hd
  rw [← e] at hu ⊢
  exact grade_endpoint G hg h0 he hw hu ht

theorem pressure_recovery (hk : 2 ≤ k) : pressureRecovery k := by
  intro L w b u hc h hu hlt
  obtain ⟨x,hx,hb⟩ := exists_between hlt
  exact ⟨x,program_strict hk hc h (hu.trans hx) hb,hx⟩

theorem price_delay (hk : 2 ≤ k) : priceDelay k :=
  priceDelay_of_optimalBranches hk (optimalBranches_proof k)

theorem treeEndpoint_le_beta (hk : 2 ≤ k) {L : SplitRows k}
    (hc : canonicalRows L) : treeEndpoint L ≤ beta k := by
  have hv : 0 ≤ treeEndpoint L :=
    div_nonneg (treeValue_nonneg L hk) (by linarith [treeValue_nonneg L hk])
  obtain ⟨w,hw⟩ := (program_iff_endpoint L hk hv).mpr le_rfl
  exact program_le_beta hk (pressure_recovery hk) hc hw

end
end Rigidity
