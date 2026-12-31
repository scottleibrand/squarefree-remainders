import BendVolume
import AirySmoothMean

/-! A direct exponential test for the far endpoint. The test slope can be
spent gradually on the area charges, including across flat steps. -/
noncomputable section
open Real Set MeasureTheory
namespace AiryODE.Bend
variable {s b t p q d C : ℝ} {f : ℝ → ℝ}

theorem tilt_pdf (hs : 0 < s) (ht : t*s < 1) (x : ℝ) :
    pdf s x * exp (t*(x-s)) = (exp (-(t*s))/(1-t*s)) * pdf (s/(1-t*s)) x := by
  have a : 0 < 1-t*s := by linarith
  unfold pdf
  rw [mul_assoc,← exp_add,← mul_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div]
  rw [show -(s⁻¹*x)+t*(x-s) = -(t*s) + -((s/(1-t*s))⁻¹*x) by field_simp;ring,
    exp_add]
  field_simp
  rw [div_self (by linarith)]

theorem mgf (hs : 0 < s) (ht : t*s < 1) :
    (∫ z, exp (t*z) ∂noise s) = exp (-(t*s))/(1-t*s) := by
  have a : 0 < 1-t*s := by linarith
  rw [noise_integral hs (by fun_prop)]
  simp_rw [tilt_pdf hs ht,integral_const_mul,pdf_mass (div_pos hs a),mul_one]

theorem exp_moment (hs : 0 < s) (ht : t*s < 1) :
    Integrable (fun z => exp (t*z)) (noise s) := by
  by_contra h
  have q := mgf hs ht
  rw [integral_undef h] at q
  exact (div_pos (exp_pos _) (sub_pos.mpr ht)).ne q

theorem mgf_upper (hs : 0 < s) (hb : s ≤ b) (ht : t*s ≤ 1/2) :
    (∫ z, exp (t*z) ∂noise s) ≤ exp (2*b^2*t^2) := by
  have a : t*s < 1 := by linarith
  have ap := sub_pos.mpr a
  rw [mgf hs a,← log_le_log_iff (by positivity) (exp_pos _),log_div
    (exp_pos _).ne' ap.ne',log_exp,log_exp]
  have e := one_sub_inv_le_log_of_pos ap
  have x : -(t*s)-(1-(1-t*s)⁻¹) = (t*s)^2/(1-t*s) := by field_simp; ring
  have r : (t*s)^2 / (1-t*s) ≤ 2*(t*s)^2 := by
    rw [div_le_iff₀ ap]
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (t*s))]
  have v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hb 2) (sq_nonneg t)
  linarith only [e,x,r,v]

theorem step_exponential (hs : 0 < s) (hb : s ≤ b) (ht : t*s ≤ 1/2)
    (hd : p-d ≤ t) (hc : 0 ≤ C) (hf : ∀ y, 0 ≤ f y)
    (ub : ∀ y, 0 ≤ y → f y ≤ C*exp (p*y)) (x : ℝ) :
    step s d f x ≤ C*exp (2*b^2*t^2) * exp (t*x) := by
  have i : Integrable (fun z => C*exp (t*z)*exp (t*x)) (noise s) :=
    ((exp_moment hs (by linarith : t*s < 1)).const_mul C).mul_const _
  rw [step,kernel]
  by_cases hx : 0 ≤ x
  · rw [cut_right hx]
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
      Smoothing.arrival_nn _ hf (x+id z)) i ?_).trans ?_
    swap
    · rw [integral_mul_const,integral_const_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mgf_upper hs hb ht) hc)
        (exp_pos _).le
    filter_upwards with z
    simp only [arrival,id_eq]
    rcases le_or_gt 0 (x+z) with y|y
    · rw [cut_right y]
      refine (mul_le_mul_of_nonneg_left (ub _ y) (exp_pos _).le).trans ?_
      rw [mul_left_comm,← exp_add,mul_assoc C,← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_right hd y])) hc
    · rw [cut_left y,mul_zero];positivity
  rw [cut_left (lt_of_not_ge hx)]
  positivity

#print axioms mgf
#print axioms mgf_upper
#print axioms step_exponential
end AiryODE.Bend
