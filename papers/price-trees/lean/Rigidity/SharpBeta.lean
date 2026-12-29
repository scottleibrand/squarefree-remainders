import Rigidity.SharpBetaSupport
import Rigidity.Recovery
import Rigidity.PressProof

/-! The three-row exponent follows from two finite pressure updates and
one supporting entropy vector. No named numerical FGK value is an input. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
namespace SharpBeta
variable {L : SplitRows 3} {p : Prices 3}

theorem minimax_upper (hc : canonicalRows L) :
    ∃ q ∈ conePrices L, ∀ i : Fin 3, netPressure L i.val q ≤ critical := by
  obtain ⟨t,ht,hq⟩ := (dual_cone (L:=L)).normal (by decide)
  let q : Prices 3 := fun i => t * dual i
  have hsum : t * (1+ratio) = 1 := by
    have h : ∑ i, q i = 1 := hq.1.2
    rw [pair_total] at h
    simp only [q,dual_zero,dual_one] at h
    linarith
  have he : t * (log 3 - 1) = critical := by
    rw [←critical_eq,←mul_assoc,hsum,one_mul]
  have hs (A : SplitSet 3) : lowerSurplus L A q = t * lowerSurplus L A dual := by
    rw [lowerSurplus,lowerPress_scale (p:=dual) ht.le (fun i => rfl),lowerSurplus,mul_sub,mul_sum]
  refine ⟨q,hq,fun i => ?_⟩
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl|rfl|rfl
  · simpa [netPressure,pressEmpty] using critical_pos.le
  · rw [net_lower hc,first_set,hs,first_value hc,he]
  rw [net_lower hc,last_set,hs,full_value hc,he]

theorem tree (hc : canonicalRows L) : treeValue L = critical := by
  obtain ⟨p,hp,hu,w,hw,hl⟩ := treeValue_attained L (by decide)
  obtain ⟨i,hi⟩ := minimax_lower hc hp
  obtain ⟨q,hq,h⟩ := minimax_upper hc
  refine le_antisymm ((hl q hq).trans ?_) (hi.trans (hu i))
  refine le_trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw.1 i))) ?_
  rw [←sum_mul,hw.2,one_mul]

theorem endpoint (hc : canonicalRows L) : treeEndpoint L = (log 3 - 1) / (log 3 + ratio) := by
  rw [treeEndpoint,tree hc]
  have ht := ratio_pos
  rw [div_eq_div_iff (by linarith [critical_pos]) (by linarith [log_three_gt_d9])]
  linarith [critical_eq]

end SharpBeta

theorem sharpBetaThree :
    beta 3 = (log 3 - 1) / (log 3 + log (3 / 2) / log (2 / (exp 1 - 1))) := by
  have hk : 2 ≤ (3:ℕ) := by decide
  obtain ⟨L,hc,he⟩ := (optimal_tree hk (pressureUpper_proof hk) (pressure_recovery hk)).1
  exact he.symm.trans (SharpBeta.endpoint hc)

end
end Rigidity
