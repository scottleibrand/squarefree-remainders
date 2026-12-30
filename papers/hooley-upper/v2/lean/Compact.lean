import Plane
import Pair
open MeasureTheory Real StickFour DeltaLimit Set Filter Topology
noncomputable section
namespace PeakUpper
def terms14 (t u : ℝ) : Terms := NewCap.pair (NewCap.axis t) (NewCap.axis u)
def actual (p : ℝ × ℝ) := raw p.1 p.2 1 / 6

lemma highMajor (t u : ℝ) {a : ℝ} (ha : 0 < a) :
    L t u a ≤ 1/a+excess (terms14 t u) a := by
  obtain ⟨hi,he⟩ := poly_integral (terms14 t u) ha
  rw [← he]
  apply integral_mono_of_nonneg
  · filter_upwards with x
    unfold kernel
    positivity
  · exact hi
  · filter_upwards with x
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    simpa only [kernel,poly,terms14,abs_mul] using NewCap.centered t u x

theorem highEnvelope (t u : ℝ) :
    actual (t,u) ≤ min 1 (exp (-penalty (terms14 t u) 1)) := by
  have h := comparison (terms14 t u) (G t u) (L t u)
    (fun _ ha => g_bound t u (by linarith))
    (fun _ ha => ode t u (by linarith))
    (fun _ ha => highMajor t u (by linarith))
  simpa only [actual,G,one_pow,one_mul] using le_min (g_bound t u zero_lt_one).2 h

lemma evenZ (ω : Path) (t : ℝ) : Z ω (-t) = Z ω t := by
  apply tendsto_nhds_unique (zlim ω (-t))
  simpa only [neg_mul,neg_div,cos_neg] using zlim ω t

lemma swap_actual (t u : ℝ) : actual (u,t) = actual (t,u) := by
  simp only [actual,raw,D,charge,joint,mul_comm (Z _ (u*_)) (Z _ (t*_))]

lemma flip_actual (t u : ℝ) : actual (t,-u) = actual (t,u) := by
  simp only [actual,raw,D,charge,joint,neg_mul u,evenZ]
theorem mass_bound {cap : ℝ × ℝ → ℝ} (dom : ∀ p, actual p ≤ cap p) (hc : Integrable cap plane) :
    Integrable (fun ω => mass ω ^ 2) sticks ∧
    (∫ ω, mass ω ^ 2 ∂sticks) * π^2 ≤ 3/2 * ∫ p, cap p ∂plane := by
  have le (p : ℝ × ℝ) : (∫ q, mix p q ∂paths) ≤ 6*cap p := by
    rw [mix_raw,mul_comm]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<6)).mp (dom p)
  have hi : Integrable (Function.uncurry mix) (plane.prod paths) := by
    rw [integrable_prod_iff (by unfold Function.uncurry mix joint; fun_prop)]
    refine ⟨Filter.Eventually.of_forall mix_int,(hc.const_mul 6).mono' ?_ ?_⟩
    · exact (show Measurable (fun z : (ℝ × ℝ) × ℝ × Path => ‖mix z.1 z.2‖)
        by unfold mix joint; fun_prop).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (le p)
    filter_upwards [xpos] with q h
    exact (Real.norm_eq_abs _).trans (abs_of_nonneg (mix_pos p q h))
  have hm := hi.integral_prod_right.integral_prod_right
  simp only [Function.uncurry_apply_pair,inner] at hm
  have massi := hm.const_mul ((2*π)^2)⁻¹
  simp only [← mul_assoc,inv_mul_cancel₀ (by positivity : (2*π)^2 ≠ 0),one_mul] at massi
  refine ⟨massi,?_⟩
  have z := integral_mono hi.integral_prod_left (hc.const_mul 6) le
  change (∫ p, ∫ q, mix p q ∂paths ∂plane) ≤ _ at z
  erw [integral_integral_swap hi,integral_prod_symm _ hi.integral_prod_right] at z
  simp only [Function.uncurry_apply_pair,inner,integral_const_mul] at z
  linarith only [z]


#print axioms highEnvelope
end PeakUpper
