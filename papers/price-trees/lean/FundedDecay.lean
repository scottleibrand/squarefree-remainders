import Vanishing
import Critical

/-! The slope bounds and calibrated price comparison supply all the
hypotheses used in the proof of vanishing mark probabilities. -/
namespace Ties
open Finset Real Filter
open scoped Topology
noncomputable section
variable {p μ : Word → ℝ} {d lo hi K : ℝ}

namespace Current
variable (G : Current p μ d lo hi)
include G

theorem distribution (H : Growth p) : Distribution μ :=
  ⟨fun i => (G.positive H i).le,G.unit,fun _ _ e => G.level_sum e⟩

theorem trial_input (H : Growth p) (pass : Pass p) (Y : SlopeBounds p (1/100))
    (hK : 0 < K) (pr : Prices p d K) : TrialInput p μ := by
  obtain ⟨t,ht,eq⟩ := threshold G.dpos G.low G.high hK
  let hL := div_pos G.high Y.pos
  let T := powerClock H G.dpos hL
  have hi₀ := G.high
  have lo₀ := G.low
  have b : 0 < t*lo/(2*(hi/(1/100))) := by positivity
  have s : ScheduleInput T (t*lo/(2*(hi/(1/100)))) := by
    intro U m Q
    obtain ⟨V,c,h⟩ := G.funds H Y.pos ht eq pr U
    exact ⟨V,h.subset,h.trials H Y pass Q⟩
  apply (LocalBounds.measured b (ScheduleInput.localBounds H s)).trials.smaller
  intro i
  unfold T
  rw [power_weight]
  apply (G.above _).trans
  exact mul_le_mul_of_nonneg_right (by norm_num; linarith) (rpow_nonneg (H.pos _).le _)

theorem decay (H : Growth p) (pass : Pass p) (Y : SlopeBounds p (1/100))
    (hK : 0 < K) (pr : Prices p d K) (D) :
    Tendsto (share μ (Tied p D)) atTop (𝓝 0) :=
  vanishing (G.distribution H) H G.dpos G.low G.high G.below G.above
    (G.trial_input H pass Y hK pr) D

end Current
#print axioms Current.distribution
#print axioms Current.trial_input
#print axioms Current.decay
end
end Ties
