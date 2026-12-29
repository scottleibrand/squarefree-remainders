import StickCoefficient
import FairComplex
import ActualMax

/-! The random subset-sum interpretation of the leading coefficient.
The law of the fair bits is evaluated with the partition held fixed. -/
noncomputable section
open Filter Topology MeasureTheory Real DeltaLimit
namespace Hooley
open StickFour

def densityAt (ω : Path) (y : ℝ) : ℝ := invert (bits (piece ω)) y
def maximum (ω : Path) : ℝ := height (piece ω)

/-- A continuous probability density supported on the unit interval,
with a maximum attained there and a real Fourier inversion formula. -/
theorem subset_sums :
    ∀ᵐ ω ∂sticks,
      HasSum (piece ω) 1 ∧ Integrable (fun u => ‖bits (piece ω) u‖) ∧
      Continuous (densityAt ω) ∧ (∀ y, 0 ≤ densityAt ω y) ∧
      (∀ y ∉ Set.Icc (0:ℝ) 1, densityAt ω y = 0) ∧
      (∫ y, densityAt ω y) = 1 ∧
      Fair.law (piece ω) = volume.withDensity (fun y => ENNReal.ofReal (densityAt ω y)) ∧
      IsGreatest (Set.range (densityAt ω)) (maximum ω) ∧
      (∃ y ∈ Set.Icc (0:ℝ) 1, densityAt ω y = maximum ω) ∧
      ∀ y, (↑(densityAt ω y) : ℂ) = ∫ u, phase y u * bits (piece ω) u := by
  filter_upwards [full_mass,identification.1] with ω h hi
  have hs := (piece_summable ω).hasSum
  rw [h] at hs
  obtain ⟨hc,hn,hz,ha,hl,hg,hm⟩ :=
    Fair.subset_density hs (fun j => (piece_unit ω j).1) hi
  exact ⟨hs,hi,hc,hn,hz,ha,hl,hg,hm,Fair.complex_formula hs⟩

/-- The coefficient is the expected squared maximum divided by π².
The common coefficient and all limits are unconditional. -/
theorem distribution :
    Integrable (fun ω => maximum ω ^ 2) sticks ∧
    3 / (π^2 * (3/2 - log 2)) ≤ (∫ ω, maximum ω ^ 2 ∂sticks) / π^2 ∧
    ∀ w : ℝ, 0 < w → Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (⨆ a : ℝ, (↑(n.divisors.filter fun d : ℕ =>
          Real.log d ∈ Set.Ioc a (a + w)).card : ℝ)) ^ 2) /
            (x * Real.log x)) atTop
      (𝓝 (w ^ 2 * ((∫ ω, maximum ω ^ 2 ∂sticks) / π^2))) := by
  obtain ⟨_,_,h,_,ht⟩ := identification
  exact ⟨h,CenterWindow.improved ht,ht⟩

#print axioms subset_sums
#print axioms distribution
end Hooley
