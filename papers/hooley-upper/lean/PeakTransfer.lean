import HooleyDistribution
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open MeasureTheory Real DeltaLimit StickFour Filter Topology
namespace PeakUpper

def mass (ω : Path) : ℝ := ∫ u, ‖bits (piece ω) u‖

theorem peak_bound : ∀ᵐ ω ∂sticks, Hooley.maximum ω ^ 2 ≤ mass ω ^ 2 := by
  filter_upwards [Hooley.subset_sums] with ω h
  obtain ⟨_,_,_,_,_,_,_,_,⟨y,_,hy⟩,hf⟩ := h
  have hb := norm_integral_le_integral_norm (μ := volume) (fun u => phase y u * bits (piece ω) u)
  rw [← hf y,hy,Complex.norm_real,Real.norm_eq_abs] at hb
  simp_rw [norm_mul,show ∀ u, ‖phase y u‖ = 1 from fun u => wave_one _,one_mul] at hb
  simpa only [mass,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2

def compact : ℝ := 52932467367615531703514553 / 2417851639229258349412352

theorem transfer (hi : Integrable (fun ω => mass ω ^ 2) sticks)
    (h : (∫ ω, mass ω ^ 2 ∂sticks) * π^2 ≤ 12*(compact+9/100)) :
    ∃ c : ℝ, c < 2.71 ∧ ∀ w : ℝ, 0 < w → Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (⨆ a : ℝ, (↑(n.divisors.filter fun d : ℕ =>
          Real.log d ∈ Set.Ioc a (a + w)).card : ℝ)) ^ 2) /
            (x * Real.log x)) atTop (𝓝 (w ^ 2 * c)) := by
  refine ⟨_,?_,Hooley.distribution.2.2⟩
  have k := integral_mono_ae Hooley.distribution.1 hi peak_bound
  apply (div_lt_iff₀ (by positivity : 0 < π^2)).2
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ π^2)
  have hp : (3.14159:ℝ)^4 ≤ π^4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [pi_gt_d20]) _
  unfold compact at h
  linarith only [hp,h,mul_le_mul_of_nonneg_right k (sq_nonneg π)]

#print axioms transfer
end PeakUpper
