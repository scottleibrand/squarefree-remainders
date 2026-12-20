module

public import Grid
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact exponential growth at fixed side length. -/
open Filter Topology

public section

namespace Grid

private lemma constant_root (C : ℝ) (hc : 0 < C) :
    Tendsto (fun d : ℕ => C ^ (d : ℝ)⁻¹) atTop (𝓝 1) := by
  have hi : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa only [Real.rpow_def_of_pos hc, mul_zero, Real.exp_zero] using
    (hi.const_mul (Real.log C)).rexp

private lemma squeeze_root (B C : ℝ) (hb : 0 < B) (hc : 0 < C)
    (f : ℕ → ℝ) (hl : ∀ d, B ^ d ≤ f d) (hu : ∀ d, f d ≤ C * B ^ d) :
    Tendsto (fun d => f d ^ (d : ℝ)⁻¹) atTop (𝓝 B) := by
  have hi : Tendsto (fun d : ℕ => C ^ (d : ℝ)⁻¹ * B) atTop (𝓝 B) := by
    simpa only [one_mul] using (constant_root C hc).mul_const B
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    simpa only [Real.pow_rpow_inv_natCast hb.le hd.ne'] using
      Real.rpow_le_rpow (pow_nonneg hb.le d) (hl d) (show (0 : ℝ) ≤ (d : ℝ)⁻¹ by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    have pos : 0 ≤ f d := le_trans (pow_nonneg hb.le d) (hl d)
    simpa only [Real.mul_rpow hc.le (pow_nonneg hb.le d),
      Real.pow_rpow_inv_natCast hb.le hd.ne'] using
      Real.rpow_le_rpow pos (hu d) (show (0 : ℝ) ≤ (d : ℝ)⁻¹ by positivity)

/-- With n fixed, the d-th root of the true single-ruler minimum tends to √(2n+2). -/
theorem growth (n : ℕ) (hn : 0 < n) :
    Tendsto (fun d : ℕ => (marks d n : ℝ) ^ (1 / (d : ℝ))) atTop
      (𝓝 (Real.sqrt (2 * ((n : ℝ) + 1)))) := by
  have h := squeeze_root (2 * ((n : ℝ) + 1)) (((n : ℝ) + 3)^2)
    (by positivity) (by positivity) (fun d => (marks d n : ℝ)^2)
    (fun d => by exact_mod_cast marks_lower d n hn)
    (fun d => by exact_mod_cast marks_upper d n hn)
  apply h.sqrt.congr'
  filter_upwards with d
  have hp : 0 ≤ (marks d n : ℝ) := by positivity
  change Real.sqrt (((marks d n : ℝ)^2) ^ (d : ℝ)⁻¹) = _
  rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_mul (sq_nonneg _),
    ← Real.rpow_natCast_mul hp, show (↑(2 : ℕ) : ℝ) * ((d : ℝ)⁻¹ * (1/2)) = (d : ℝ)⁻¹ by ring]

end Grid
