import Rigidity.ExchSubSweep
import Rigidity.LowerOrderMax
import Rigidity.LowerOrderStep

/-! Diminishing returns for incomparable terminal splits.
No differentiability of a maximizing law or assumption of distinct
prices enters the proof. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

theorem lowerSubmod_of_oneStep (hb : exchOneStep) (hmax : lowerOrderMax) : lowerSubmod := by
  intro k hk L hc p hp A ha v w hne hv hw hAv hAw
  have g : exchPair L A v w := ⟨ha,hne,hv,hw,hAv,hAw⟩
  obtain ⟨D⟩ := pressCuts_exists (fun i => (hp.1 i).le)
  have ho : ∀ i j, p i < p j → D.order i < D.order j :=
    fun i j h => lt_of_not_ge fun e => h.not_ge (D.ordered _ _ e)
  have bound (i : Slot k) (_hi : i ∈ univ) : p i ≤ ∑ j, p j :=
    single_le_sum (fun j _ => (hp.1 j).le) (mem_univ _)
  have pos := (hp.1 v).trans_le (bound _ (mem_univ _))
  obtain ⟨C,_,hS,hF⟩ := exchSchedule hb hmax hk hc hp g ho
    (T := univ) (fun _ _ _ _ => mem_univ _) pos bound
  have le := exchSquare.sum hF pos hne g.left g.swap.left
  have hv' : v ∉ insert w A := by simp [hne,hv]
  rw [(hS _ ha).last,(hS _ g.both).last,(hS _ hAv).last,(hS _ hAw).last,
    sum_insert hv',sum_insert hw,sum_insert hv]
  linear_combination le

theorem lowerSubmod_proof : lowerSubmod :=
  lowerSubmod_of_oneStep exchOneStep_proof lowerOrderMax_proof

end
end Rigidity
