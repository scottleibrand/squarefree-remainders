import Height

/-! A common interface for the finite-band maximum and the window transfer. -/
noncomputable section
open Filter Topology MeasureTheory Set
namespace DeltaLimit

def truncatePhi (R : ℝ) (x n : ℕ) : ℝ → ℂ :=
  (Icc (-R) R).indicator (phi n (Real.log x)⁻¹)

def bandHeight (R : ℝ) (x n : ℕ) : ℝ :=
  sSup (insert 0 (Set.range (invert (truncatePhi R x n))))

def BandConvergence : Prop :=
  ∀ R : ℝ, 0 < R → ∃ c : ℝ, Tendsto (fun x : ℕ =>
    (∑ n ∈ Finset.Icc 1 x, weight (fun _ => 1) n * bandHeight R x n ^ 2) /
      total (fun _ => 1) x) atTop (𝓝 c)

end DeltaLimit
