import AiryTaylor
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Integrate the killed Taylor inequality against a centered jump law. -/
noncomputable section
open Real Set MeasureTheory
namespace AiryODE

theorem killed_eq (x : ℝ) : killed x = F (max x 0) := by
  rcases le_total 0 x with hx|hx
  · simp [killed,hx]
  · rw [max_eq_right hx, F0]
    rcases hx.eq_or_lt with rfl|h
    · simp [killed]
    · simp [killed,not_le.mpr h]

@[fun_prop] theorem ckilled : Continuous killed := by
  simp_rw [show killed = fun x => F (max x 0) from funext killed_eq]
  fun_prop

theorem F_jets (t : ℝ) : F t ≤ jets t := by
  unfold jets
  linarith only [le_abs_self (F t),abs_nonneg (G t),abs_nonneg (J t),abs_nonneg (K t)]

theorem killed_bound : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |killed t| ≤ C := by
  obtain ⟨C,hc,h⟩ := jets_decay 0
  refine ⟨C,hc,fun t => ?_⟩
  rw [abs_of_nonneg (killed_nonneg _),killed_eq]
  exact (F_jets _).trans (by simpa using h (max t 0) (by linarith [le_max_right t 0]))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem killed_integrable {h : Ω → ℝ} (hi : Integrable h μ) (t : ℝ) :
    Integrable (fun x => killed (t+h x)) μ := by
  obtain ⟨C,_,b⟩ := killed_bound
  exact (integrable_const C).mono'
    (ckilled.comp_aestronglyMeasurable ((integrable_const t).add hi).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact b _)

theorem mean {h : Ω → ℝ} {C t v m : ℝ}
    (step : ∀ y, poly t y - C*exp (-t)* |y|^3 ≤ killed (t+y))
    (hc : 0 ≤ C) (hi : Integrable h μ)
    (h2 : Integrable (fun x => h x^2) μ) (h3 : Integrable (fun x => |h x|^3) μ)
    (center : (∫ x, h x ∂μ) = 0) (var : (∫ x, h x^2 ∂μ) = v)
    (third : (∫ x, |h x|^3 ∂μ) ≤ m) :
    (1+v/2*(z+t))*F t - C*exp (-t)*m ≤ ∫ x, killed (t+h x) ∂μ := by
  have ia : Integrable (fun x => F t + G t*h x) μ :=
    (integrable_const _).add (hi.const_mul _)
  have ib : Integrable (fun x => poly t (h x)) μ := ia.add (h2.const_mul _)
  have l : (∫ x, poly t (h x) - C*exp (-t)* |h x|^3 ∂μ) ≤
      ∫ x, killed (t+h x) ∂μ := integral_mono (ib.sub (h3.const_mul _))
        (killed_integrable hi t) (fun x => step _)
  rw [integral_sub ib (h3.const_mul _),integral_const_mul] at l
  unfold poly at l
  rw [integral_add ia (h2.const_mul _),integral_add (integrable_const _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,center,var,integral_const] at l
  simp only [probReal_univ,one_smul,J] at l
  linarith only [l,mul_le_mul_of_nonneg_left third (mul_nonneg hc (exp_pos (-t)).le)]

theorem scaled_mean {Z : Ω → ℝ} {C t a m s : ℝ}
    (step : ∀ y, poly t y - C*exp (-t)* |y|^3 ≤ killed (t+y))
    (hc : 0 ≤ C) (hs : 0 ≤ s) (hi : Integrable Z μ)
    (h2 : Integrable (fun x => Z x^2) μ) (h3 : Integrable (fun x => |Z x|^3) μ)
    (center : (∫ x, Z x ∂μ) = 0) (var : (∫ x, Z x^2 ∂μ) = a)
    (third : (∫ x, |Z x|^3 ∂μ) ≤ m) :
    (1+(s^2*a)/2*(z+t))*F t - C*exp (-t)*(s^3*m) ≤
      ∫ x, killed (t+ -s*Z x) ∂μ := by
  have e (x : Ω) : (-s*Z x)^2 = s^2*Z x^2 := by ring
  have f (x : Ω) : |-s*Z x|^3 = s^3* |Z x|^3 := by
    rw [abs_mul,abs_neg,abs_of_nonneg hs,mul_pow]
  refine mean (h := fun x => -s*Z x) step hc (hi.const_mul _) ?_ ?_ ?_ ?_ ?_
  · simp_rw [e]; exact h2.const_mul _
  · simp_rw [f]; exact h3.const_mul _
  · rw [integral_const_mul,center,mul_zero]
  · simp_rw [e]; rw [integral_const_mul,var]
  · simp_rw [f]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left third (pow_nonneg hs _)

#print axioms killed_integrable
#print axioms mean
#print axioms scaled_mean
end AiryODE

namespace AiryODE
theorem potential_tail : ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 0, (z+t)^2 * F t ≤ C * exp (-t) := by
  obtain ⟨C,hc,d⟩ := jets_decay 3
  refine ⟨(1-z)^2*C,mul_pos (sq_pos_of_pos (by linarith [z_neg])) hc,fun t ht => ?_⟩
  have b : |z+t| ≤ (1-z)*exp t := by
    apply (abs_add_le _ _).trans
    rw [abs_of_neg z_neg,abs_of_nonneg ht]
    have u := mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr ht) (neg_pos.mpr z_neg).le
    linarith only [u,add_one_le_exp t]
  have p : (z+t)^2 ≤ ((1-z)*exp t)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) b 2
  refine (mul_le_mul p ((F_jets t).trans (d _ (by linarith))) (F_nonneg ht) (sq_nonneg _)).trans ?_
  rw [mul_pow, sq (exp t),← exp_add]
  have e := exp_add (t+t) (-3*t)
  rw [show t+t+ -3*t = -t by ring] at e
  rw [e]
  exact le_of_eq (by ring)

theorem cancel {θ f m loss : ℝ} (hf : 0 ≤ f) (hθ : -1 ≤ θ)
    (hl : 0 ≤ loss) (hm : (1+θ)*f - loss ≤ m) :
    f - (θ^2*f + exp 1 * loss) ≤ exp (-θ)*m := by
  have a := mul_le_mul_of_nonneg_right (add_one_le_exp (-θ))
    (mul_nonneg (show 0 ≤ 1+θ by linarith) hf)
  have b := mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (show -θ ≤ 1 by linarith)) hl
  linarith only [a,b,mul_le_mul_of_nonneg_left hm (exp_pos (-θ)).le]

#print axioms potential_tail
#print axioms cancel
end AiryODE
