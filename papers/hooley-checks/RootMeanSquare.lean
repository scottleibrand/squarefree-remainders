import Hooley

/-! The root mean square corollary with the exact number of terms in
the average, at real cutoffs. -/
open Filter Topology Finset Real
namespace Hooley

theorem root_mean_square {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun x : ℝ => (∑ n ∈ Icc 1 ⌊x⌋₊, (f n)^2) /
        (x * log x)) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ =>
        √((∑ n ∈ Icc 1 ⌊x⌋₊, (f n)^2) / (⌊x⌋₊:ℝ)) / √(c*log x))
        atTop (𝓝 1) := by
  have a := tendsto_nat_floor_div_atTop (R:=ℝ)
  have t := ((h.div a one_ne_zero).div_const c).sqrt
  rw [div_one,div_self hc.ne',sqrt_one] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx0 := zero_lt_one.trans hx
  have hn : (0:ℝ) < ⌊x⌋₊ := by
    exact_mod_cast (show 1 ≤ ⌊x⌋₊ from Nat.le_floor (by simpa using hx.le))
  have hl := log_pos hx
  rw [← Real.sqrt_div (by positivity)]
  congr 1
  simp only [Pi.div_apply]
  field_simp

#print axioms root_mean_square

/-- The usual Hooley function at width one, with the same c for all widths. -/
theorem rms_unit :
    ∃ c : ℝ, 0 < c ∧
      (∀ w : ℝ, 0 < w → Tendsto (fun x : ℝ =>
          (∑ n ∈ Icc 1 ⌊x⌋₊, (DeltaLimit.delta n w)^2) /
            (x * log x)) atTop (𝓝 (w^2 * c))) ∧
      Tendsto (fun x : ℝ =>
        √((∑ n ∈ Icc 1 ⌊x⌋₊, (DeltaLimit.delta n 1)^2) / (⌊x⌋₊:ℝ)) / √(c*log x))
        atTop (𝓝 1) := by
  obtain ⟨c,_,hc,h⟩ := second_moment
  refine ⟨c,hc,h,root_mean_square hc ?_⟩
  have t := h 1 zero_lt_one
  rw [one_pow, one_mul] at t
  exact t

#print axioms rms_unit

end Hooley
