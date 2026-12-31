import PowerTwo
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory Real AiryClock PowerGate
open scoped ENNReal
noncomputable section
namespace Draw
variable {σ : Type*} [MeasurableSpace σ]

structure Rule (σ : Type*) [MeasurableSpace σ] where
  weight : σ → ℝ → ℝ → ℝ
  step : σ → ℝ → ℝ → σ
  mw : Measurable (fun p : (σ × ℝ) × ℝ => weight p.1.1 p.1.2 p.2)
  ms : Measurable (fun p : (σ × ℝ) × ℝ => step p.1.1 p.1.2 p.2)
  nn : ∀ x s y, 0 ≤ weight x s y

namespace Rule
variable (D : Rule σ)
def kernel (x : σ) (s : ℝ) : Measure σ :=
  (volume.withDensity (fun y => ENNReal.ofReal (D.weight x s y))).map (D.step x s)

theorem wt (x : σ) (s : ℝ) : Measurable (D.weight x s) :=
  D.mw.comp (measurable_prodMk_left (x := (x,s)))
theorem st (x : σ) (s : ℝ) : Measurable (D.step x s) :=
  D.ms.comp (measurable_prodMk_left (x := (x,s)))

theorem kernelMeas : Measurable (fun p : σ × ℝ => D.kernel p.1 p.2) := by
  apply Measure.measurable_of_measurable_coe
  intro A h
  have hm : Measurable (Function.uncurry (fun p : σ × ℝ => fun y =>
      (D.step p.1 p.2 ⁻¹' A).indicator (fun z => ENNReal.ofReal (D.weight p.1 p.2 z)) y)) := by
    exact D.mw.ennreal_ofReal.indicator (h.preimage D.ms)
  have eq (p : σ × ℝ) : D.kernel p.1 p.2 A =
      ∫⁻ y, (D.step p.1 p.2 ⁻¹' A).indicator (fun z => ENNReal.ofReal (D.weight p.1 p.2 z)) y := by
    rw [kernel,Measure.map_apply (D.st ..) h,withDensity_apply _ (h.preimage (D.st ..)),
      lintegral_indicator (h.preimage (D.st ..))]
  simp_rw [eq]
  exact hm.lintegral_prod_right

theorem eval (x : σ) (s : ℝ) {f : σ → ℝ} (hf : Measurable f) :
    (∫ z, f z ∂D.kernel x s) = ∫ y, D.weight x s y * f (D.step x s y) := by
  rw [kernel,integral_map (D.st x s).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (D.wt x s).ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) ]
  simp only [ENNReal.toReal_ofReal (D.nn _ _ _),smul_eq_mul]

theorem integ (x : σ) (s : ℝ) {f : σ → ℝ} (hf : Measurable f) :
    Integrable f (D.kernel x s) ↔ Integrable (fun y => D.weight x s y * f (D.step x s y)) := by
  rw [kernel,integrable_map_measure hf.aestronglyMeasurable (D.st x s).aemeasurable,
    integrable_withDensity_iff_integrable_smul' (D.wt x s).ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (D.nn _ _ _),smul_eq_mul]

theorem average {f : ℝ → σ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : (ℝ × σ) × ℝ =>
      ∫ z, f (p.1.1+p.2) z ∂D.kernel p.1.2 p.2) := by
  have eq (p : (ℝ × σ) × ℝ) := D.eval p.1.2 p.2
    (f := f (p.1.1+p.2)) (hf.comp measurable_prodMk_left)
  simp_rw [eq]
  let k := fun p : ((ℝ × σ) × ℝ) × ℝ => ((p.1.1.2,p.1.2),p.2)
  have mk : Measurable k := by unfold k; fun_prop
  have m : Measurable (fun p : ((ℝ × σ) × ℝ) × ℝ =>
      D.weight p.1.1.2 p.1.2 p.2 * f (p.1.1.1+p.1.2) (D.step p.1.1.2 p.1.2 p.2)) :=
    (D.mw.comp mk).mul (hf.comp (Measurable.prodMk (by fun_prop) (D.ms.comp mk)))
  exact m.stronglyMeasurable.integral_prod_right'.measurable
end Rule
end Draw
