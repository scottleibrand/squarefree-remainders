import Leading
import Tent
open MeasureTheory Filter Topology Set
noncomputable section
namespace DeltaLimit.Tent

def dilate (b : ℝ) (u : ℝ) := J (u*b⁻¹)
lemma scale {b : ℝ} (hb : 0 < b) (y : ℝ) :
    invert (dilate b) y = b * invert J (y*b) := by
  have eq : (fun u => phase y u * dilate b u) =
      fun u => (fun v => phase (y*b) v * J v) (u*b⁻¹) := by
    funext u
    unfold dilate phase
    dsimp
    rw [show 2*Real.pi*(u*b⁻¹)*(y*b) = 2*Real.pi*u*y by field_simp]
  unfold invert
  rw [eq, Measure.integral_comp_mul_right (fun v => phase (y*b) v * J v),
    inv_inv, abs_of_pos hb, Complex.real_smul, Complex.re_ofReal_mul]

lemma prob {b : ℝ} (hb : 0 < b) : Cloud.Noise (invert (dilate b)) := by
  have eq : invert (dilate b) = fun y => b * invert J (y*b) := funext (scale hb)
  rw [eq]
  refine ⟨fun y => mul_nonneg hb.le (noise.nn _),
    (noise.int.comp_mul_right' hb.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_mul_right (invert J), noise.prob,
    smul_eq_mul, mul_one, abs_of_pos (inv_pos.mpr hb), mul_inv_cancel₀ hb.ne']

lemma area {b : ℝ} (hb : 0 < b) (d : ℝ) :
    (∫ y in Icc (-d) d, invert (dilate b) y) =
      ∫ y in Icc (-(d*b)) (d*b), invert J y := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  have eq : (Icc (-d) d).indicator (invert (dilate b)) =
      fun y => b * (Icc (-(d*b)) (d*b)).indicator (invert J) (y*b) := by
    funext y
    simp only [indicator, mem_Icc, ← neg_mul, mul_le_mul_iff_left₀ hb, scale hb]
    split <;> simp_all
  rw [eq, integral_const_mul,
    Measure.integral_comp_mul_right ((Icc (-(d*b)) (d*b)).indicator (invert J)),
    smul_eq_mul, abs_of_pos (inv_pos.mpr hb), ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]

theorem cut (d : ℝ) (hd : 0 < d) : Nonempty (Cut d) := by
  let s (b : ℝ) := Icc (-(d*b)) (d*b)
  have mono : Monotone s := fun _ _ h =>
    Icc_subset_Icc (neg_le_neg (mul_le_mul_of_nonneg_left h hd.le))
      (mul_le_mul_of_nonneg_left h hd.le)
  have all : (⋃ b, s b) = univ := by
    apply eq_univ_of_forall
    intro x
    apply mem_iUnion.mpr
    refine ⟨|x|/d, ?_⟩
    unfold s
    rw [mul_div_cancel₀ _ hd.ne']
    exact ⟨neg_abs_le _, le_abs_self _⟩
  have lim := tendsto_setIntegral_of_monotone (fun b => show MeasurableSet (s b)
    from measurableSet_Icc) mono (noise.int.integrableOn)
  rw [all, setIntegral_univ, noise.prob] at lim
  obtain ⟨b,hb,harea⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (lim.eventually_const_lt (show 1-d < 1 by linarith))).exists
  refine ⟨⟨dilate b, ji.comp_mul_right' (inv_ne_zero hb.ne'),
    ct.comp (continuous_id.mul_const _), ?_, ?_, b, hb, ?_, prob hb, ?_⟩⟩
  · simp [dilate, J, tent]
  · intro u
    unfold dilate J
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ tent _ from le_max_right _ _)]
    exact max_le (sub_le_self _ (abs_nonneg _)) zero_le_one
  · intro u hu
    apply outside
    rw [abs_mul, abs_of_pos (inv_pos.mpr hb), ← div_eq_mul_inv, le_div_iff₀ hb, one_mul]
    exact hu.le
  · rw [area hb]
    exact harea.le
end DeltaLimit.Tent

namespace DeltaLimit
/-- Fixed-width second-moment transfer. All sampling and analytic number
theory inputs remain explicit. No smoothing or regularity hypothesis. -/
theorem transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : ℕ → ℝ} {x : ℕ → ℕ} {P : Ω × ℝ → ℂ} {H : Ω → ℝ}
    (s : Sampling μ ρ x P H) {a w : ℝ} (hw : 0 < w)
    (main : Tendsto (fun i => total ρ (x i) / ((x i:ℝ)*(Real.log (x i))^3)) atTop (𝓝 a))
    (est : PairEstimate ρ x) :
    sqInt μ H ∧
    Tendsto (fun i => target ρ (x i) w / ((x i:ℝ)*Real.log (x i))) atTop
      (𝓝 (a * (w^2 * second μ H))) := by
  obtain ⟨A⟩ := Tent.cut 1 zero_lt_one
  obtain ⟨V⟩ := build s A est
  exact ⟨peak_finite V s.measH s.nnH, leading s hw main est (fun d hd _ => Tent.cut d hd)⟩
end DeltaLimit
