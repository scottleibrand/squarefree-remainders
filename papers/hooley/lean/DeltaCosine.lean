import DeltaCutoff
import Reduction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Specialize to the Fourier convention of DeltaLimit. The bound
depends only on the frequency band, including for x as small as 2. -/
noncomputable section
open Real DeltaLimit
namespace DeltaOrder

lemma primes_eq (x : ℕ) : primes x = (x+1).primesBelow := by
  rw [Nat.primesBelow_eq_filter_range]
  rfl

lemma cosine_eq (x : ℕ) (t : ℝ) :
    cosine (primes x) (recWeight (fun _ => 1)) (angle x) t =
      sharp x (2*π*t/log x) := by
  rw [primes_eq]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold recWeight angle
  rw [one_div]
  congr 2
  ring

private lemma freq_corr {L : ℝ} (hL : 0 < L) (t : ℝ) :
    0 ≤ log (L⁻¹ + |2*π*t/L|) + model (log L) t ∧
    log (L⁻¹ + |2*π*t/L|) + model (log L) t ≤ log (2*π) := by
  have he : L⁻¹ + |2*π*t/L| = (1+2*π*|t|)/L := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2*π),abs_of_pos hL]
    ring
  have hp : 1 ≤ 2*π := by linarith [Real.two_le_pi]
  rw [he,log_div (by positivity) hL.ne',model]
  have lo : log (1+|t|) ≤ log (1+2*π*|t|) :=
    log_le_log (by positivity) (by nlinarith [abs_nonneg t])
  have hi : log (1+2*π*|t|) ≤ log (2*π*(1+|t|)) :=
    log_le_log (by positivity) (by linarith)
  rw [log_mul (by positivity) (by positivity)] at hi
  constructor <;> linarith

theorem band_cosine (B : ℝ) (hB : 0 < B) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (x : ℕ), 0 < log x → ∀ t : ℝ, |t| ≤ B*log x →
      |cosine (primes x) (recWeight (fun _ => 1)) (angle x) t -
        model (log (log x)) t| ≤ E := by
  obtain ⟨C,hC,h⟩ := sharp_uniform (2*π*B) (by positivity)
  have hp : 0 ≤ log (2*π) := log_nonneg (by linarith [Real.two_le_pi])
  refine ⟨C+log (2*π),by positivity,?_⟩
  intro x hx t ht
  have hb : |2*π*t/log x| ≤ 2*π*B := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*π),abs_of_pos hx,
      div_le_iff₀ hx,mul_assoc (2*π) B]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  obtain ⟨l,u⟩ := abs_le.mp (h x _ hx hb)
  obtain ⟨lo,hi⟩ := freq_corr hx t
  rw [cosine_eq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem cosineBound {x : ℕ → ℕ} (size : ∀ i, 0 < log (x i)) :
    CosineBound (fun _ => 1) x := by
  intro B hB
  obtain ⟨E,hE,h⟩ := band_cosine B hB
  exact ⟨E,hE,fun i => h (x i) (size i)⟩

#print axioms cosineBound
end DeltaOrder
