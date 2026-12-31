import ArcCentre
import AiryZeroDigits
import TripleAirySum

/-! Certified value of the actual curved spectral coefficient in the
lower clock, with exact conversion from intrinsic to global time. -/
noncomputable section
open Real Set MeasureTheory
namespace AiryODE.Arc
open TripleCount TripleEntropy

variable {x v : ℝ}
def intrinsic (v : ℝ) := (-z)*primitive density (TripleEntropy.join v)

theorem factor_point {c f : ℝ} (h : x ∈ span) (hc : 0 < c) (hf : 0 < f) :
    c * root3 (f^2 * (1/(c*x*(x-1)*f^2))^2 / 2) =
      root3 c * amp (x*((x-1)*f)) := by
  obtain ⟨p,t⟩ := span_pos h
  apply (Odd.pow_inj (show Odd 3 from ⟨1,rfl⟩)).mp
  rw [amp,mul_pow,mul_pow,root3_pow (by positivity),root3_pow hc.le,
    root3_pow (by positivity)]
  field_simp

theorem price_point (hc : 0 < centre v) (h : x ∈ span) :
    centre v * curvePrice v x = root3 (centre v) * ((-z)*density x) := by
  simp only [curvePrice,curveFee,flatBend,max_eq_right h.1,AiryODE.energy]
  change centre v * (-z * root3 ((shape x)^2 *
    (1/(centre v*x*(x-1)*(shape x)^2))^2/2)) = _
  rw [mul_left_comm (centre v),factor_point h hc (shape_pos h),density,den]
  ring

theorem cost_formula (p : 0 < v) (e : equation v = 0) (hc : 0 < centre v) :
    airyCost v = intrinsic v * root3 (centre v) := by
  rw [airyCost,curveIntegral,intrinsic,primitive,mul_comm _ (root3 _),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun _ h => price_point hc
    (between span_base (in_span p e) h))

theorem z_band : Band (-z) 2338107410459767038489197252 2338107410459767038489197253 := by
  have h := Numeric.largest
  norm_num [Band,num,scale]
  constructor <;> linarith only [h.1,h.2]

theorem centre_root_band (p : 0 < v) (h : v ≤ 1) (e : equation v = 0) :
    Band (root3 (centre v)) 535000720782179931324707954 535000720782179931324717358 := by
  have y := centre_band p h e
  have r : 0 ≤ root3 (centre v) := rpow_nonneg y.nn _
  rw [Band,← pow_le_pow_iff_left₀ (num_nn _) r (by decide : (3:ℕ)≠0),
    ← pow_le_pow_iff_left₀ r (num_nn _) (by decide : (3:ℕ)≠0),root3_pow y.nn]
  exact ⟨le_trans (by norm_num [num,scale]) y.1, y.2.trans (by norm_num [num,scale])⟩

theorem intrinsic_band (p : 0 < v) (h : v ≤ 1) (e : equation v = 0) :
    Band (intrinsic v) 142059828677129367589388464 142059828677129367589535850 :=
  z_band.mul (price_band p h e) _ _ (by decide +kernel)

theorem airy_band (p : 0 < v) (h : v ≤ 1) (e : equation v = 0) :
    Band (airyCost v) 76002110736457206232144318 76002110736457206232224507 := by
  rw [cost_formula p e ((centre_band p h e).pos (by decide))]
  exact (intrinsic_band p h e).mul (centre_root_band p h e) _ _ (by decide +kernel)

theorem airy_digits (p : 0 < v) (h : v ≤ 1) (e : equation v = 0) :
    7600211073645720623214 / 10^23 < airyCost v ∧
    airyCost v < 7600211073645720623223 / 10^23 := by
  have a := airy_band p h e
  exact ⟨lt_of_lt_of_le (by norm_num [num,scale]) a.1,
    lt_of_le_of_lt a.2 (by norm_num [num,scale])⟩

#print axioms factor_point
#print axioms cost_formula
#print axioms centre_root_band
#print axioms intrinsic_band
#print axioms airy_band
#print axioms airy_digits
end AiryODE.Arc
