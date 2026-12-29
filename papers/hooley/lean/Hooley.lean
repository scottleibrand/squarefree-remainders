import Statement
import FullWidth
import ProfileClosed

/-! Unconditional second moment of the Erdős–Hooley function. -/
noncomputable section
open Filter Topology Finset DeltaLimit
namespace Hooley

/-- The leading coefficient is a limit of finite-band second moments.
The integer cutoff in the two limits is then removed below. -/
theorem with_bands :
    ∃ b : ℝ → ℝ, ∃ c : ℝ, 0 < c ∧
      (∀ R : ℝ, 0 < R → Tendsto (fun x : ℕ =>
        (∑ n ∈ Icc 1 x, weight (fun _ => 1) n * bandHeight R x n ^ 2) /
          total (fun _ => 1) x) atTop (𝓝 (b R))) ∧
      Tendsto b atTop (𝓝 (Real.pi^2 * c)) ∧
      ∀ w : ℝ, 0 < w → Tendsto (fun x : ℕ =>
        (∑ n ∈ Icc 1 x, delta n w ^ 2) / ((x:ℝ)*Real.log x)) atTop (𝓝 (w^2*c)) :=
  fromBands bandConvergence

private theorem real_cutoff (f : ℕ → ℝ) {c : ℝ}
    (h : Tendsto (fun n : ℕ => f n / ((n:ℝ) * Real.log n)) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ => f ⌊x⌋₊ / (x * Real.log x)) atTop (𝓝 c) := by
  have a := tendsto_nat_floor_div_atTop (R:=ℝ)
  have b : Tendsto (fun x : ℝ => Real.log ⌊x⌋₊ / Real.log x) atTop (𝓝 1) := by
    have t := (((a.log one_ne_zero).div_atTop Real.tendsto_log_atTop).add_const 1)
    rw [zero_add] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hx0 := zero_lt_one.trans hx
    have hu : (0:ℝ) < ⌊x⌋₊ := by exact_mod_cast (show 1 ≤ ⌊x⌋₊ from Nat.le_floor (by simpa using hx.le))
    have hl := Real.log_pos hx
    rw [Real.log_div hu.ne' hx0.ne']
    field_simp
    ring
  have t := ((h.comp (tendsto_nat_floor_atTop (α:=ℝ))).mul a).mul b
  rw [mul_one,mul_one] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  have hn : 1 < (⌊x⌋₊:ℝ) := by exact_mod_cast (show 2 ≤ ⌊x⌋₊ from Nat.le_floor (by simpa using hx))
  have hx1 : 1 < x := by linarith
  have h0 := zero_lt_one.trans hn
  have h1 := Real.log_pos hn
  have h2 := Real.log_pos hx1
  have h3 := zero_lt_one.trans hx1
  simp only [Function.comp_apply]
  field_simp

/-- The full real-cutoff statement in Statement.lean. -/
theorem second_moment : statement := by
  obtain ⟨_, c, hc, _, _, h⟩ := with_bands
  have h1 : Tendsto (Width.P 1) atTop (𝓝 c) := by
    have u := h 1 zero_lt_one
    rw [one_pow,one_mul] at u
    exact u
  refine ⟨c, constant_lower h1, hc, fun w hw => ?_⟩
  exact real_cutoff (fun m => ∑ n ∈ Icc 1 m, delta n w ^ 2) (h w hw)

#print axioms with_bands
#print axioms second_moment
end Hooley
