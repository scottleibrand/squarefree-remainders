import Rigidity.MemoryChecks

/-! A finite convexity argument replaces integration by parts in
the time change. The extra linear term keeps a unit endpoint gain. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {e x y z : ℝ} {n m : ℕ}

def memoryPower (e x : ℝ) : ℝ := x^(1+42*e)
def memorySlope (e x : ℝ) : ℝ := (1+42*e)*x^(42*e)
def memoryClock (e x : ℝ) : ℝ := x+100*memoryPower e x

theorem memory_power_zero (he : 0 < e) : memoryPower e 0 = 0 :=
  zero_rpow (by positivity : (1+42*e:ℝ) ≠ 0)

theorem memory_power_nonneg (hx : 0 ≤ x) (e : ℝ) : 0 ≤ memoryPower e x :=
  rpow_nonneg hx _

theorem memory_slope_nonneg (hx : 0 ≤ x) (he : 0 < e) : 0 ≤ memorySlope e x := by
  unfold memorySlope; positivity

theorem memory_slope_mul (hx : 0 ≤ x) (he : 0 < e) :
    memorySlope e x * x = (1+42*e)*memoryPower e x := by
  rcases hx.eq_or_lt with h|h
  · rw [←h,mul_zero,memory_power_zero he,mul_zero]
  rw [memorySlope,memoryPower,add_comm 1 (42*e),rpow_add_one h.ne',mul_assoc]

theorem memory_slope_mono (he : 0 < e) (hx : 0 ≤ x) (h : x ≤ y) :
    memorySlope e x ≤ memorySlope e y :=
  mul_le_mul_of_nonneg_left (rpow_le_rpow hx h (by positivity)) (by positivity)

theorem memory_clock_mono (he : 0 < e) (hx : 0 ≤ x) (h : x ≤ y) :
    memoryClock e x ≤ memoryClock e y :=
  add_le_add h (mul_le_mul_of_nonneg_left (rpow_le_rpow hx h (by positivity)) (by norm_num))

theorem memory_tangent (he : 0 < e) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    memorySlope e x * (y-x) ≤ memoryPower e y - memoryPower e x := by
  rcases hx.eq_or_lt with h|h
  · rw [←h,memorySlope,zero_rpow (by positivity : (42*e:ℝ) ≠ 0),
      memory_power_zero he,mul_zero,zero_mul,sub_zero]
    exact memory_power_nonneg hy _
  have hu := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ y/x-1 by linarith [div_nonneg hy h.le])
    (show 1 ≤ 1+42*e by linarith)
  rw [add_sub_cancel,div_rpow hy h.le] at hu
  have hv := (le_div_iff₀ (by positivity)).mp hu
  rw [show 1+42*e = 42*e+1 by ring,rpow_add_one h.ne'] at hv
  unfold memorySlope memoryPower
  rw [show 1+42*e = 42*e+1 by ring,rpow_add_one h.ne']
  field_simp at hv
  linarith only [hv]

theorem memory_scale_log : (124/100:ℝ) ≤ log (7/2) := by
  have h := log_le_log (by norm_num : (0:ℝ)<2^9) (by norm_num : (2:ℝ)^9 ≤ (7/2)^5)
  rw [log_pow,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith [Real.log_two_gt_d9]

theorem memory_scale_bound (he : 0 < e) (he' : e ≤ 1/1000000) :
    39/1000 + 2*e ≤ (39/1000-e/50)*(7/2:ℝ)^(42*e) := by
  have h : 1 + 124/100*(42*e) ≤ (7/2:ℝ)^(42*e) := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<7/2)]
    linarith only [add_one_le_exp (log (7/2)*(42*e)),
      mul_le_mul_of_nonneg_right memory_scale_log (by positivity : 0 ≤ 42*e)]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 39/1000-e/50))
  nlinarith

end
end Rigidity
