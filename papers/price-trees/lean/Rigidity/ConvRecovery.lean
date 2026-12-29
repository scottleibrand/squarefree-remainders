import Rigidity.ConvBranch
import Rigidity.ConvErasure

/-! Unconditional pressure recovery through a delayed schedule.
Each occupied cell uses a convex mixture of the projected responses
of sorted maximizers. Every active initial part of each slot's
schedule has positive net entropy, and the total pays the endpoint. -/
namespace Rigidity
open Finset
noncomputable section

theorem splitErasure_proof (k : ℕ) : splitErasure k :=
  splitErasure_of_branches (optimalBranches_proof k)

theorem delay_of_program {k : ℕ} {L : SplitRows k} {w : Fin k → ℝ} {b u : ℝ}
    (hk : 2 ≤ k) (hc : canonicalRows L) (h : splitProgram L w b) (hp : 0 < u) (hu : u < b) :
    ∃ z : Fin k → ℝ, (∀ i, 0 ≤ z i) ∧ (∑ i, z i = 1-u) ∧
      splitTime z u = splitTime w b ∧ delayedSchedule L z u := by
  obtain ⟨z,hz,hs,ht,hp'⟩ := pricePlan_of_program hk h hu
  exact ⟨z,hz,hs,ht,delay_of_pricePlan (splitErasure_proof k) hc hp hz hp'⟩

end
end Rigidity
