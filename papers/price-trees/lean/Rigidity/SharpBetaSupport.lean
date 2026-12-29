import Rigidity.SharpBetaPressure
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
namespace SharpBeta
variable {L : SplitRows 3} {p : Prices 3}

theorem net_lower (hc : canonicalRows L) (i : Fin 3) (p : Prices 3) :
    netPressure L i.val p = lowerSurplus L (initialSplits i) p := by
  rw [lowerSurplus,lowerPress_initial hc,netPressure,initialSplits,sum_filter]

theorem first_set : initialSplits (1 : Fin 3) = {0} := by
  ext i; fin_cases i <;> norm_num [initialSplits]

theorem last_set : initialSplits (2 : Fin 3) = univ := by
  ext i; fin_cases i <;> norm_num [initialSplits]

theorem support (hc : canonicalRows L) (hp : p ∈ conePrices L)
    (he : p 0 * ratio ≤ p 1) :
    critical ≤ lowerSurplus L univ p := by
  obtain ⟨μ,hμ,_,heq,hl⟩ := lowerOrderMax_proof (by decide) hc dual_cone
    full_ideal dual_sorted
  have hbot : splitBottom L 1 univ := by
    intro i hi h
    have h' := (direct _ _).mp h
    simp at h'
  have huv := (bottom_score ((full_ideal (L:=L)).full (by decide)) hbot
    (mem_univ _) hμ (hl _ Subset.rfl full_ideal _ (mem_univ _))).1
  let g := lowerGradient L 1 μ univ
  have hg : critical ≤ g 1 := by
    simp only [g,lowerGradient,mem_univ,↓reduceIte]
    linarith [critical_small, log_two_gt_d9]
  have hprice : priceEval dual g = log 3 - 1 := by
    rw [show priceEval dual g = _ from lowerGradient_value,←heq]
    exact full_value hc
  have hsum : p 0 + p 1 = 1 := (pair_total _).symm.trans hp.1.2
  have hbound : critical ≤ priceEval p g := by
    rw [priceEval,pair_total,dual_zero,dual_one,one_mul] at hprice
    rw [priceEval,pair_total]
    calc
      _ = p 0 * ((1+ratio)*critical) + (p 1 - p 0*ratio)*critical := by
        linear_combination -critical * hsum
      _ ≤ p 0 * (g 0 + ratio*g 1) + (p 1 - p 0*ratio)*g 1 := by
        rw [critical_eq,←hprice]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr he))
      _ = _ := by ring
  exact hbound.trans (lowerGradient_le hμ)

theorem minimax_lower (hc : canonicalRows L) (hp : p ∈ conePrices L) :
    ∃ i : Fin 3, critical ≤ netPressure L i.val p := by
  rcases le_total (p 0 * ratio) (p 1) with h|h
  · refine ⟨2,?_⟩
    rw [net_lower hc,last_set]
    exact support hc hp h
  refine ⟨1,?_⟩
  rw [net_lower hc,first_set,one_value hc p (hp.1.1 _),←critical_eq]
  have he : p 0 + p 1 = 1 := (pair_total _).symm.trans hp.1.2
  rw [←mul_assoc]
  exact le_mul_of_one_le_left critical_pos.le (by linarith)
end SharpBeta
end
end Rigidity
