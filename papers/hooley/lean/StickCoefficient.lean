import ProfileIdentification
import ProfileInfinite
import StickBandBase

/-! Identification of the arithmetic coefficient as the expectation of the
squared maximum for independent Beta(1,4) breaks and fair subset sums.
The height is defined by the inverse Fourier integral. -/
noncomputable section
open Filter Topology MeasureTheory Real Finset DeltaLimit DivisorProfile
namespace StickFour

def profile (ω : Path) : Space := fun j =>
  ⟨power ω (j+1),power_unit (by omega) ω⟩

theorem profile_measurable : Measurable profile :=
  Measurable.of_eval (fun j => (power_meas (j+1)).subtype_mk)

theorem profile_law : ProfileLaw sticks profile := fun J => moment_limit J

def prefixPieces (ω : Path) (m : ℕ) : Pieces :=
  ⟨range m,piece ω,fun i _ => piece_unit ω i,piece_cap ω m⟩

theorem profile_supported (ω : Path) : Supported (profile ω) (bits (piece ω)) := by
  refine ⟨prefixPieces ω,tendsto_pi_nhds.mpr ?_,fun u => summable_bits (piece_summable ω) u⟩
  intro j
  apply tendsto_subtype_rng.mpr
  simp only [Pieces.state_val]
  exact (piece_power (j:=j+1) (by omega) ω).tendsto_sum_tsum_nat

theorem spectrum_measurable : Measurable (fun z : Path × ℝ => bits (piece z.1) z.2) :=
  measurable_spectrum piece_summable (fun i => (piece_cont i).measurable)

theorem inverse_maximum : ∀ᵐ ω ∂sticks, IsLUB
    (insert 0 (Set.range (invert (bits (piece ω))))) (height (piece ω)) := by
  filter_upwards [full_mass] with ω h
  have hs := (piece_summable ω).hasSum
  rw [h] at hs
  exact height_spec hs

def coefficient : ℝ := (∫ ω, height (piece ω)^2 ∂sticks) / π^2

theorem identification :
    (∀ᵐ ω ∂sticks, Integrable (fun u => ‖bits (piece ω) u‖)) ∧
    Integrable (fun ω => (∫ u, ‖bits (piece ω) u‖) ^ 2) sticks ∧
    Integrable (fun ω => height (piece ω) ^ 2) sticks ∧
    1 / π^2 ≤ coefficient ∧
    ∀ w : ℝ, 0 < w → Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, delta n w ^ 2) / (x*log x)) atTop
        (𝓝 (w^2 * coefficient)) :=
  identify_constant profile_measurable profile_law full profile_supported
    spectrum_measurable (measurable_maximum spectrum_measurable) inverse_maximum

#print axioms profile_law
#print axioms profile_supported
#print axioms identification
end StickFour
