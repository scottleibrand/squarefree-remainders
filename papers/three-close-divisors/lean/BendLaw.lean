import AirySpectral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Centered exponential increments. The scale is the mean gap, not the
rate or the charge. We keep the Lebesgue integral visible for applications. -/

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace AiryODE.Bend
variable {s : ℝ}

def pdf (s t : ℝ) := s⁻¹ * exp (-(s⁻¹*t))

def gap (s : ℝ) : Measure ℝ :=
  (volume.restrict (Ici 0)).withDensity (fun t => ENNReal.ofReal (pdf s t))

def noise (s : ℝ) : Measure ℝ := (gap s).map (fun t => t-s)

theorem pdf_pos (hs : 0 < s) (t : ℝ) : 0 < pdf s t := by
  unfold pdf
  positivity

theorem gap_nonneg (s : ℝ) : ∀ᵐ t ∂gap s, 0 ≤ t :=
  withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ici)

theorem gap_integral (hs : 0 < s) (f : ℝ → ℝ) :
    (∫ t, f t ∂gap s) = ∫ t in Ici 0, pdf s t * f t := by
  unfold gap
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun t => ENNReal.ofReal (pdf s t)) by unfold pdf;fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pdf_pos hs _).le,smul_eq_mul]

theorem noise_integral (hs : 0 < s) {f : ℝ → ℝ} (mf : Measurable f) :
    (∫ z, f z ∂noise s) = ∫ t in Ici 0, pdf s t * f (t-s) := by
  rw [noise, integral_map (by fun_prop) mf.aestronglyMeasurable,gap_integral hs]

theorem moment (hs : 0 < s) (n : ℕ) :
    (∫ t, t^n ∂gap s) = s^n * n.factorial := by
  have q := integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n:ℝ)+1) (by positivity) (inv_pos.mpr hs)
  simp only [add_sub_cancel_right,Real.rpow_natCast,one_div,inv_inv,
    rpow_add hs,rpow_one,Gamma_nat_eq_factorial] at q
  rw [gap_integral hs,integral_Ici_eq_integral_Ioi]
  simp only [pdf, mul_assoc, mul_comm (exp _) (_ ^ n), integral_const_mul,q]
  field_simp

theorem int_pow (hs : 0 < s) (n : ℕ) : Integrable (fun t => t^n) (gap s) := by
  by_contra h
  have q := moment hs n
  rw [integral_undef h] at q
  have hp : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  exact (show 0 < s^n * (n.factorial : ℝ) by positivity).ne q

theorem gap_prob (hs : 0 < s) : IsProbabilityMeasure (gap s) := by
  rw [isProbabilityMeasure_iff_real]
  simpa only [pow_zero,integral_const,smul_eq_mul,mul_one,Nat.factorial_zero,
    Nat.cast_one] using moment hs 0

theorem noise_prob (hs : 0 < s) : IsProbabilityMeasure (noise s) := by
  let := gap_prob hs
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr this

theorem mean (hs : 0 < s) : (∫ z, z ∂noise s) = 0 := by
  let := gap_prob hs
  have a : Integrable (fun t => t) (gap s) := by simpa using int_pow hs 1
  have e : (∫ t, t ∂gap s) = s := by simpa using moment hs 1
  rw [noise, integral_map (by fun_prop) (by fun_prop),
    integral_sub a (integrable_const s),e,integral_const]
  simp

theorem variance (hs : 0 < s) : (∫ z, z^2 ∂noise s) = s^2 := by
  let := gap_prob hs
  have a : Integrable (fun t => t) (gap s) := by simpa using int_pow hs 1
  have e : (∫ t, t ∂gap s) = s := by simpa using moment hs 1
  rw [noise,integral_map (by fun_prop) (by fun_prop)]
  simp only [show ∀ t : ℝ, (t-s)^2 = t^2 - 2*s*t + s^2 from fun t => by ring]
  rw [integral_add ((int_pow hs 2).sub' (a.const_mul (2*s))) (integrable_const _),
    integral_sub (int_pow hs 2) (a.const_mul (2*s)),integral_const_mul, e,
    moment hs, integral_const]
  norm_num [Nat.factorial]
  ring

theorem third (hs : 0 < s) : Integrable (fun z => |z|^3) (noise s) ∧
    (∫ z, |z|^3 ∂noise s) ≤ 28*s^3 := by
  let := gap_prob hs
  have b : Integrable (fun t => 4*t^3+4*s^3) (gap s) :=
    ((int_pow hs 3).const_mul (4:ℝ)).add (integrable_const (4*s^3))
  have p : ∀ᵐ t ∂gap s, |t-s|^3 ≤ 4*t^3+4*s^3 := by
    filter_upwards [gap_nonneg s] with t ht
    simpa only [sub_eq_add_neg,abs_neg,abs_of_nonneg ht,abs_of_pos hs] using abs_cube t (-s)
  have a : Integrable (fun t => |t-s|^3) (gap s) := by
    refine b.mono' (by fun_prop) ?_
    simpa only [Real.norm_eq_abs,abs_pow,abs_abs] using p
  rw [noise,integrable_map_measure (by fun_prop) (by fun_prop),integral_map (by fun_prop)
    (by fun_prop)]
  refine ⟨a,(integral_mono_ae a b p).trans ?_⟩
  rw [integral_add ((int_pow hs 3).const_mul (4:ℝ)) (integrable_const _),
    integral_const_mul,integral_const,moment hs]
  norm_num [Nat.factorial]
  linarith

#print axioms gap_integral
#print axioms noise_integral
#print axioms moment
#print axioms noise_prob
#print axioms mean
#print axioms variance
#print axioms third
end AiryODE.Bend

namespace AiryODE.Bend
variable {a b u v s d : ℝ}

/-- A single arrival, with mean gap s and dimensionless charge d. -/
def jump (ha : 0 < a) (hs : s ∈ Icc a b) (hd : d ∈ Icc u v) :
    Jump line (a^2) (b^2) u v (28*b^3) where
  μ := noise s
  prob := noise_prob (ha.trans_le hs.1)
  a := s^2
  variance := ⟨pow_le_pow_left₀ ha.le hs.1 2,
    pow_le_pow_left₀ (ha.le.trans hs.1) hs.2 2⟩
  d := d
  charge := hd
  centered := mean (ha.trans_le hs.1)
  variance_eq := variance (ha.trans_le hs.1)
  finite := (third (ha.trans_le hs.1)).1
  third := (third (ha.trans_le hs.1)).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.le.trans hs.1) hs.2 3) (by norm_num))

#print axioms jump
end AiryODE.Bend
