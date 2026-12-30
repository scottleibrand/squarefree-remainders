import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
namespace StefOrder
open MeasureTheory Filter Set Topology

/-- J is the no-arrival contribution plus the integrated value at first
arrival. No everywhere differentiability of the walk maximum is assumed. -/
theorem firstArrival {J : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hc : ContinuousOn J (Icc 0 s))
    (drift : ∀ x ∈ Ico 0 s, ∀ r : ℝ, 0 < r →
        ∃ᶠ z in 𝓝[>] x, slope J x z < r) : J s ≤ J 0 := by
  exact image_le_of_liminf_slope_right_le_deriv_boundary
    (B := fun _ => J 0) (B' := fun _ => 0) hc le_rfl continuousOn_const
    (fun x _ => (hasDerivAt_const x (J 0)).hasDerivWithinAt)
    drift (show s ∈ Icc 0 s from ⟨hs,le_rfl⟩)

/-- K is the subprobability kernel of the first live jump before the
deadline. pay is the no-jump terminal contribution. Integrability of the
upper value against the kernel suffices. -/
theorem unroll {S : Type*} [MeasurableSpace S] (K : S → Measure S)
    (pay P : S → ℝ) (score : ℕ → S → ℝ)
    (base : ∀ x, score 0 x ≤ P x)
    (nn : ∀ n x, 0 ≤ score n x)
    (integrable : ∀ x, Integrable P (K x))
    (one : ∀ x, pay x + (∫ y, P y ∂K x) ≤ P x)
    (step : ∀ n x, score (n+1) x ≤ pay x + ∫ y, score n y ∂K x)
    (limit : S → ℝ) (conv : ∀ x, Tendsto (fun n => score n x) atTop (𝓝 (limit x))) :
    ∀ x, limit x ≤ P x := by
  have h : ∀ n x, score n x ≤ P x := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih =>
      intro x
      have m := integral_mono_of_nonneg (Eventually.of_forall (nn n))
        (integrable x) (Eventually.of_forall ih)
      exact (step n x).trans ((add_le_add_right m _).trans (one x))
  intro x
  exact le_of_tendsto (conv x) (Eventually.of_forall (fun n => h n x))

/-- Integrate the killed chord bound on an arbitrary probability space.
l is 3-r and h is the indicator of a killing jump. -/
theorem chordAverage {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] (v l h : S → ℝ) (b Q U : ℝ)
    (hb : b ≤ Q) (nn : ∀ x, 0 ≤ v x)
    (il : Integrable l μ) (ih : Integrable h μ)
    (cost : (∫ x, l x ∂μ) ≤ 5/4*U)
    (each : ∀ x, v x ≤ b + ((Q-b)/2)*l x - b*h x) :
    (∫ x, v x ∂μ) ≤ b+5/8*(Q-b)*U-b*(∫ x, h x ∂μ) := by
  have i1 : Integrable (fun x => b+((Q-b)/2)*l x) μ := (integrable_const (μ:=μ) b).add (il.const_mul ((Q-b)/2))
  have a := integral_mono_of_nonneg (Eventually.of_forall nn)
    (i1.sub (ih.const_mul b)) (Eventually.of_forall each)
  simp only [Pi.sub_apply] at a
  rw [integral_sub i1 (ih.const_mul b),
    integral_add (integrable_const b) (il.const_mul ((Q-b)/2)),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at a
  linarith [mul_le_mul_of_nonneg_left cost (sub_nonneg.mpr hb)]
end StefOrder
#print axioms StefOrder.firstArrival
#print axioms StefOrder.unroll
#print axioms StefOrder.chordAverage
