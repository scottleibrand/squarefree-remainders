import Height
import Separation

open Filter Topology MeasureTheory
noncomputable section
namespace DeltaLimit

def primes (x : ℕ) := (Finset.range (x+1)).filter Nat.Prime
def recWeight (ρ : ℕ → ℝ) (p : ℕ) := ρ p / p
def angle (x p : ℕ) := 2*Real.pi*Real.log p * (Real.log x)⁻¹

/-- Ordinary upper mean value comparison after normalizing by the tilt.
No requirement that the frequencies separate. -/
def MeanBound (ρ : ℕ → ℝ) (x : ℕ → ℕ) :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ (i : ℕ) (u v : ℝ),
    (∑ n ∈ Finset.Icc 1 (x i), weight ρ n *
      (‖phi n (rescale x i) u‖ * ‖phi n (rescale x i) v‖)) / total ρ (x i)
    ≤ D * Real.exp (ampSum (primes (x i)) (recWeight ρ) (angle (x i)) |u| |v| -
      4*Real.log (Real.log (x i)))

/-- Uniform on each fixed band in unscaled frequencies. -/
def CosineBound (ρ : ℕ → ℝ) (x : ℕ → ℕ) :=
  ∀ B : ℝ, 0 < B → ∃ E : ℝ, 0 ≤ E ∧ ∀ (i : ℕ) (t : ℝ),
    |t| ≤ B*Real.log (x i) →
    |cosine (primes (x i)) (recWeight ρ) (angle (x i)) t -
      model (Real.log (Real.log (x i))) t| ≤ E

theorem arithmetic {ρ : ℕ → ℝ} {x : ℕ → ℕ}
    (nn : ∀ n, 0 ≤ ρ n) (size : ∀ i, 0 < Real.log (x i))
    (mean : MeanBound ρ x) (cosBound : CosineBound ρ x) :
    PairEstimate ρ x := by
  obtain ⟨D,hD,hd⟩ := mean
  intro B hB
  obtain ⟨E,hE,he⟩ := cosBound (2*B) (by positivity)
  refine ⟨D*Real.exp (5*E), by positivity, ?_⟩
  intro i u v hu hv
  have hi := size i
  have convert (t : ℝ) (h : |t*rescale x i| ≤ B) : |t| ≤ B * Real.log (x i) := by
    rw [rescale, abs_mul, abs_of_pos (inv_pos.mpr hi), ← div_eq_mul_inv] at h
    exact (div_le_iff₀ hi).mp h
  have hn (p : ℕ) (_ : p ∈ primes (x i)) : 0 ≤ recWeight ρ p :=
    div_nonneg (nn p) (Nat.cast_nonneg _)
  have sep := separated hn (convert u hu) (convert v hv) hE
    (fun t ht => he i t (by rw [mul_assoc]; exact ht))
  refine (hd i u v).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr sep) hD).trans_eq ?_)
  rw [Real.exp_add, Real.exp_log (by unfold kernel; positivity), mul_assoc]

/-- The explicit conditional fixed-width theorem. The limit partition is
represented by its mass sequence, with the fair bits already integrated out. -/
theorem viaPrimes {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : ℕ → ℝ} {x : ℕ → ℕ} {N : ℕ → Ω → ℕ} {p : Ω → ℕ → ℝ}
    (nn : ∀ n, 0 ≤ ρ n)
    (tilt : ∀ i, Tilt μ (N i) ρ (x i))
    (size : ∀ i, 0 < Real.log (x i)) (grows : Tendsto x atTop atTop)
    (mp : ∀ j, Measurable (fun ω => p ω j)) (hp : ∀ ω, HasSum (p ω) 1)
    (alignment : ∀ᵐ ω ∂μ, Nonempty (Aligned (fun i => N i ω) (rescale x) (p ω)))
    {a w : ℝ} (hw : 0 < w)
    (main : Tendsto (fun i => total ρ (x i) / ((x i:ℝ)*(Real.log (x i))^3)) atTop (𝓝 a))
    (mean : MeanBound ρ x) (cosBound : CosineBound ρ x) :
    sqInt μ (fun ω => height (p ω)) ∧
    Tendsto (fun i => target ρ (x i) w / ((x i:ℝ)*Real.log (x i))) atTop
      (𝓝 (a * (w^2 * second μ (fun ω => height (p ω))))) :=
  fixedWidth tilt size grows mp hp alignment hw main (arithmetic nn size mean cosBound)

end DeltaLimit
