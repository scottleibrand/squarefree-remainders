import Transform
import Mathlib.Analysis.Convolution
open Real MeasureTheory Set
noncomputable section
namespace PeakUpper

lemma ode (t u : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (G t u) (4*(1/a-L t u a)*G t u a) a := by
  let f (y : ℝ) := exp (-a*y)*kernel t u y
  have hi : IntegrableOn f (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).mono'
      (by unfold f kernel; fun_prop) ?_
    filter_upwards with y
    unfold f kernel
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (exp_pos _).le
      ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_cos_le_one _))
  have c := integral_posConvolution hi (di t u ha) (ContinuousLinearMap.mul ℝ ℝ)
  simp only [ContinuousLinearMap.mul_apply'] at c
  have eq : (∫ x in Ioi (0:ℝ), -x*D t u a x) = -4 * (L t u a * raw t u a) := by
    change _ = -4 * ((∫ y in Ioi 0, f y)*(∫ x in Ioi 0, D t u a x))
    rw [← c,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have h := mem_Ioi.mp hx
    dsimp only
    rw [intervalIntegral.integral_of_le h.le,integral_Ioc_eq_integral_Ioo]
    calc
      _ = -exp (-a*x)*(x*charge t u x) := by unfold D; ring
      _ = _ := by
        rw [volterra t u x h,← mul_assoc,← integral_const_mul,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        unfold f D
        rw [show exp (-a*x) = exp (-a*y)*exp (-a*(x-y)) by rw [← exp_add]; congr 1; ring]
        ring
  have hd := raw_deriv t u ha
  rw [eq] at hd
  unfold G
  convert (((hasDerivAt_id' a).pow 4).mul hd).div_const 6 using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem envelope (t u : ℝ) :
    raw t u 1 / 6 ≤ min 1 (exp (-penalty (harmonics t u) 1)) := by
  have h := comparison (harmonics t u) (G t u) (L t u)
    (fun _ ha => g_bound t u (by linarith))
    (fun _ ha => ode t u (by linarith))
    (fun _ ha => major t u (by linarith))
  simpa only [G,one_pow,one_mul] using le_min (g_bound t u zero_lt_one).2 h

#print axioms envelope
end PeakUpper
