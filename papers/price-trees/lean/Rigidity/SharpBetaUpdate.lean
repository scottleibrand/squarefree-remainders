import Rigidity.SharpBetaParameters
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
namespace SharpBeta
variable {L : SplitRows 3} {p : Prices 3}

theorem pair_total (f : Slot 3 → ℝ) : ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two f
theorem pair_all : (univ : SplitSet 3) = insert 1 {0} := by
  ext i; fin_cases i <;> simp

theorem first_ideal : lowerIdeal L {0} := by
  intro v w h hw
  obtain ⟨rfl,rfl⟩ := (ancestor _ _).mp h
  simp at hw

theorem full_ideal : lowerIdeal L univ := fun _ _ _ _ => mem_univ _

variable (L)
theorem anc_zero : exchAnc L 0 = ∅ := by ext; simp [ancestor]
theorem anc_one : exchAnc L 1 = {0} := by ext; simp [ancestor]

theorem load_zero : exchL L dual 0 = 0 := by
  rw [exchL,pair_total]
  simp [direct]

theorem load_one : exchL L dual 1 = log 2 := by
  rw [exchL,pair_total]
  simp [direct]

theorem first_cost :
    (∑ i, exchUpdate L dual 0 0 i) = 2*log 2 - log 3 := by
  rw [pair_total]
  norm_num [exchUpdate,exchRun,exchNext,exchG,load_zero,anc_zero,pressD]

theorem second_cost :
    (∑ i, exchUpdate L dual 1 (exchUpdate L dual 0 0) i) =
      2 * ratio * log 2 - (log 3 - log 2 + ratio) := by
  let c := exchUpdate L dual 0 0
  have hc : c 0 = 2*log 2 - log 3 := by
    norm_num [c,exchUpdate,exchRun,exchNext,exchG,load_zero,anc_zero,pressD]
  have e₀ : exchCost c {0} 0 3 = c 0 := by simp [exchCost,exchSeg,sum_filter]
  have e₁ : exchCost c {0} (0+1) 3 = 0 := by simp [exchCost,exchSeg,sum_filter]
  change (∑ i, exchUpdate L dual 1 c i) = _
  rw [pair_total]
  have e : exchUpdate L dual 1 c 0 + exchUpdate L dual 1 c 1 =
      exchG ratio (log 2) (c 0) := by
    simp [exchUpdate,exchRun,exchNext,load_one,anc_one,e₀,e₁]
  rw [e,exchG,hc,show log 2 - (2*log 2 - log 3) = log 3 - log 2 by ring,
      pressD,mul_sub,ratio_equal]
  ring
end SharpBeta
end
end Rigidity
