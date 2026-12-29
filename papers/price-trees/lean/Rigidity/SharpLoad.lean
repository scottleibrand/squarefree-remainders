import Rigidity.SharpLines
import Rigidity.SharpBetaParameters

namespace Rigidity
open Real SharpBeta
noncomputable section

def sharpUniform : ℝ := 2466/100
def sharpU : ℝ := log 2 / log (2/(exp 1-1))
def sharpJ : ℝ := ratio / (ratio-1)
def sharpB : ℝ := 3 / (ratio-1)

theorem sharp_gap : sharpUniform + 23/1000 < sharpFactor := by
  unfold sharpUniform
  linarith [sharpFactor_interval.1]

theorem sharp_ratio_bounds : 267065/100000 ≤ ratio ∧ ratio ≤ 267066/100000 := by
  unfold ratio
  constructor <;> linarith [precise_cost_three.1,precise_cost_three.2]

theorem sharp_B : sharpB/2 ≤ 899/1000 := by
  rw [sharpB,div_le_iff₀ (by norm_num : (0:ℝ)<2),div_le_iff₀ (by linarith [ratio_lower])]
  linarith [sharp_ratio_bounds.1]

theorem sharp_U : sharpU ≤ 4566/1000 := by
  rw [sharpU,div_le_iff₀ (by linarith [precise_q.1])]
  linarith [precise_q.1,log_two_lt_d9]

theorem sharp_J : sharpJ ≤ 1599/1000 := by
  rw [sharpJ,div_le_iff₀ (by linarith [ratio_lower])]
  linarith [sharp_ratio_bounds.1]

theorem sharp_ratio_step : 286/100 ≤ ratio + ratio/(3*sharpU) := by
  have h : 0 < sharpU := div_pos (log_pos (by norm_num)) (by linarith [precise_q.1])
  have hx : 19/100 ≤ ratio/(3*sharpU) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [sharp_U,sharp_ratio_bounds.1]
  linarith [sharp_ratio_bounds.1]

variable {r : ℝ}

theorem sharp_branch_load (hr : ratio ≤ r) :
    r + (1+sharpB*(r-ratio))/2 ≤ sharpUniform * sharpSaving (log 2) r := by
  have hb := mul_le_mul_of_nonneg_right sharp_B (sub_nonneg.mpr hr)
  unfold sharpUniform
  linarith [sharp_lam_line (lt_of_lt_of_le ratio_pos hr),sharp_ratio_bounds.1]

theorem sharp_second_load (hr : 3 ≤ r) :
    r + 1/2 + log 3 - 1 ≤ sharpUniform * sharpSaving (log 2) r := by
  unfold sharpUniform
  linarith [sharp_lam_line (by linarith : 0 < r), log_three_lt_d9]

theorem sharp_only_load (hr : 286/100 ≤ r) :
    r + 1 + sharpB*(r-ratio)/2 ≤ sharpUniform * sharpSaving (1/2) r := by
  have hb := mul_le_mul_of_nonneg_right sharp_B
    (by linarith [sharp_ratio_bounds.2] : 0 ≤ r-ratio)
  unfold sharpUniform
  linarith [sharp_half_line (by linarith : 0 < r),sharp_ratio_bounds.1]

theorem sharp_move_load (hr : 286/100 ≤ r) :
    sharpU/ratio + sharpJ ≤ sharpUniform * sharpSaving (log 2) r := by
  have ht : sharpU/ratio ≤ 171/100 := by
    rw [div_le_iff₀ ratio_pos]
    linarith [sharp_U,sharp_ratio_bounds.1]
  unfold sharpUniform
  linarith [sharp_lam_line (by linarith : 0 < r),sharp_J]

end
end Rigidity
