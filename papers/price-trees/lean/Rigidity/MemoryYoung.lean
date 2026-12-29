import Rigidity.MemoryPower

/-! Uniform single-switch gain, valid for arbitrary finite subdivisions. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {e x y z : ℝ} {n m : ℕ}

theorem memory_young (he : 0 < e) (he' : e ≤ 1/1000000) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (39/1000+2*e)*memorySlope e x*y ≤
      (39/1000-e/50)*memoryPower e y + (139/1000)*(42*e)*memoryPower e x := by
  let K := (7/2:ℝ)^(42*e)
  have hk : 0 < K := by unfold K; positivity
  have hs : memorySlope e (7/2*x) = K * memorySlope e x := by
    unfold memorySlope K
    rw [mul_rpow (by norm_num : (0:ℝ)≤7/2) hx]; ring
  have hp : memoryPower e (7/2*x) = K * (7/2) * memoryPower e x := by
    unfold memoryPower K
    rw [mul_rpow (by norm_num : (0:ℝ)≤7/2) hx,add_comm 1 (42*e),rpow_add_one
      (by norm_num : (7/2:ℝ) ≠ 0)]
  have h := memory_tangent he (by positivity : 0 ≤ 7/2*x) hy
  rw [mul_sub,memory_slope_mul (by positivity) he,hs,hp] at h
  have hb := mul_le_mul_of_nonneg_right (memory_scale_bound he he')
    (memory_power_nonneg hy e)
  have hc := mul_le_mul_of_nonneg_right
    (show (39/1000+2*e)*(7/2) ≤ 139/1000 by linarith)
    (mul_nonneg (by positivity : 0 ≤ K*(42*e)) (memory_power_nonneg hx e))
  apply le_of_mul_le_mul_left _ hk
  change (39/1000 + 2*e)*memoryPower e y ≤ (39/1000-e/50)*K*memoryPower e y at hb
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 39/1000+2*e), hb,hc]

def memoryAdj (e x t : ℝ) := memoryPower e t - memorySlope e x * t

theorem memoryAdj_down (he : 0 < e) (hy : 0 ≤ y) (hz : y ≤ z) (hx : z ≤ x) :
    memoryAdj e x z ≤ memoryAdj e x y := by
  have h := memory_tangent he (hy.trans hz) hy
  have h' := mul_le_mul_of_nonneg_right
    (memory_slope_mono he (hy.trans hz) hx) (sub_nonneg.mpr hz)
  unfold memoryAdj
  linarith only [h,h']

theorem memoryAdj_up (he : 0 < e) (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ z) :
    memoryAdj e x y ≤ memoryAdj e x z := by
  have h := memory_tangent he (hx.trans hy) (hx.trans (hy.trans hz))
  have h' := mul_le_mul_of_nonneg_right (memory_slope_mono he hx hy) (sub_nonneg.mpr hz)
  unfold memoryAdj
  linarith only [h,h']

end
end Rigidity
