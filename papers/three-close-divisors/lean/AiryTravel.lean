import AiryBump
import NoGap

/-! The price of one step of a moving and expanding bump in the
coordinate of the previous band. Positive curvature at its edges
pays the displacement, uniformly over all allowed jump distributions. -/
noncomputable section
open Real MeasureTheory
namespace AiryODE

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} {a A M s d K t : ℝ}

theorem abs_cube (x y : ℝ) : |x+y|^3 ≤ 4*|x|^3 + 4*|y|^3 := by
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 3).trans ?_
  linarith only [mul_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y)) (sq_nonneg (|x|-|y|))]

theorem bump_integrable (hk : 0 < K) (i : Integrable Z μ) (t : ℝ) :
    Integrable (fun x => bump K (t + Z x)) μ := by
  apply (integrable_const (1+K)).mono'
    ((cbump K).comp_aestronglyMeasurable ((integrable_const t).add i).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (bump_nonneg hk _)]
  exact bump_le hk _

def offset (d s : ℝ) (Z : Ω → ℝ) (x : Ω) := d + -s*Z x

theorem offset_integrable (i : Integrable Z μ) (d s : ℝ) :
    Integrable (offset d s Z) μ := (integrable_const _).add (i.const_mul _)

theorem offset_sq (law : Law μ Z a A M) (d s : ℝ) :
    Integrable (fun x => offset d s Z x ^ 2) μ ∧
      (∫ x, offset d s Z x ^ 2 ∂μ) = d^2+s^2*a := by
  have e (x : Ω) : offset d s Z x ^ 2 = d^2 + (-2*d*s)*Z x + s^2*Z x^2 := by
    unfold offset;ring
  have i : Integrable (fun x => d^2+(-2*d*s)*Z x) μ :=
    (integrable_const _).add (law.i.const_mul _)
  simp_rw [e]
  refine ⟨i.add (law.i2.const_mul _),?_⟩
  rw [integral_add i (law.i2.const_mul _),integral_add (integrable_const _) (law.i.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,
    law.center,law.var,mul_zero,add_zero]

theorem offset_cube (law : Law μ Z a A M) (d : ℝ) (hs : 0 < s) :
    Integrable (fun x => |offset d s Z x|^3) μ ∧
      (∫ x, |offset d s Z x|^3 ∂μ) ≤ 4*|d|^3 + 4*s^3*M := by
  have b (x : Ω) : |offset d s Z x|^3 ≤ 4*|d|^3 + 4*s^3*|Z x|^3 := by
    have z := abs_cube d (-s*Z x)
    rwa [abs_mul,abs_neg,abs_of_pos hs,mul_pow,← mul_assoc] at z
  have u : Integrable (fun x => 4*|d|^3 + 4*s^3*|Z x|^3) μ :=
    (integrable_const _).add (law.i3.const_mul _)
  have m : Integrable (fun x => |offset d s Z x|^3) μ := by
    apply u.mono'
    · exact (show Continuous (fun x : ℝ => |x|^3) by fun_prop).comp_aestronglyMeasurable
        (offset_integrable law.i d s).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |offset d s Z x|^3)]
    exact b x
  refine ⟨m,(integral_mono m u b).trans ?_⟩
  rw [integral_add (integrable_const _) (law.i3.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left law.third (by positivity))

theorem bump_mean (law : Law μ Z a A M) (hk : 0 < K) (ht : |t| ≤ 1)
    (d : ℝ) (hs : 0 < s) :
    bump K t + slopeB K t*d + quadB K t*(d^2+s^2*a) -
      priceB K*(4*|d|^3 + 4*s^3*M) ≤
    ∫ x, bump K (t+offset d s Z x) ∂μ := by
  have i := offset_integrable law.i d s
  have j := offset_sq law d s
  have k := offset_cube law d hs
  have ia : Integrable (fun x => bump K t + slopeB K t * offset d s Z x) μ :=
    (integrable_const _).add (i.const_mul _)
  have ib : Integrable (fun x => bump K t + slopeB K t * offset d s Z x +
    quadB K t * offset d s Z x ^ 2) μ := ia.add (j.1.const_mul _)
  have c : (∫ x, offset d s Z x ∂μ) = d := by
    unfold offset
    rw [integral_add (integrable_const _) (law.i.const_mul _),integral_const,
      probReal_univ,one_smul,integral_const_mul,law.center,mul_zero,add_zero]
  have y : (∫ x, bump K t + slopeB K t * offset d s Z x +
      quadB K t * offset d s Z x ^ 2 - priceB K * |offset d s Z x|^3 ∂μ) ≤
      ∫ x, bump K (t+offset d s Z x) ∂μ :=
    integral_mono (ib.sub (k.1.const_mul _)) (bump_integrable hk i t)
      (fun x => bump_taylor hk ht _)
  rw [integral_sub ib (k.1.const_mul _),integral_add ia (j.1.const_mul _),
    integral_add (integrable_const _) (i.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,integral_const_mul,
    c,j.2] at y
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left k.2 (priceB_pos hk).le) _) y

#print axioms offset_sq
#print axioms offset_cube
#print axioms bump_mean
end AiryODE

namespace AiryODE
variable {K t v W L h d m y : ℝ}

def moveLoss (K L W : ℝ) := 4*K*L+6*K*W

theorem moveLoss_pos (hk : 0 < K) (hl : 0 ≤ L) (hw : 0 < W) : 0 < moveLoss K L W := by
  unfold moveLoss;positivity

theorem moving (hk : 1 ≤ K) (ht : |t| ≤ 1) (hl : 0 ≤ L) (hw : 0 < W)
    (curved : 2*L+1 ≤ (4*K-1)*v)
    (drift : |d| ≤ L*h^2) (var_lo : v*h^2 ≤ y) (var_hi : y ≤ W*h^2)
    (error : priceB K*m ≤ h^2) (small : moveLoss K L W*h^2 ≤ 1/2) :
    exp (-2*(moveLoss K L W*h^2))*bump K t ≤
      bump K t + slopeB K t*d + quadB K t*y - priceB K*m := by
  have sp := room_nonneg ht
  have kp := zero_lt_one.trans_le hk
  have cp := moveLoss_pos kp hl hw
  have q := mul_le_mul (slopeB_le kp ht) drift (abs_nonneg _) (by positivity)
  rw [← abs_mul] at q
  have e : (2*L+1)*h^2 ≤ (4*K-1)*y := by
    refine (mul_le_mul_of_nonneg_right curved (sq_nonneg h)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left var_lo (by linarith)
  have u := mul_le_mul_of_nonneg_left var_hi (show 0 ≤ K*room t by positivity)
  have a := mul_le_mul_of_nonneg_left (room_bump kp t)
    (show 0 ≤ moveLoss K L W*h^2 by positivity)
  have r := mul_le_mul_of_nonneg_right (NoGap.retain (by positivity) small) (bump_nonneg kp t)
  refine r.trans ?_
  unfold quadB moveLoss at *
  linarith only [a,(abs_le.mp q).1,u,e,error]

#print axioms moving
end AiryODE

namespace AiryODE
variable {L w w' α A M h d a : ℝ}

def moveVar (L A w : ℝ) := L^2+w⁻¹^2*A
def moveThird (L M w : ℝ) := 4*L^3+4*w⁻¹^3*M

theorem moving_moments (hh : 0 < h) (hu : h ≤ 1) (hd : |d| ≤ L*h^2)
    (hw : 0 < w) (hw' : w ≤ w') (ha : a ≤ A) (hp : 0 < a) (hm : 0 ≤ M) :
    d^2+(h/w')^2*a ≤ moveVar L A w*h^2 ∧
    4*|d|^3+4*(h/w')^3*M ≤ moveThird L M w*h^3 := by
  have sc : h/w' ≤ h*w⁻¹ := by
    rw [← div_eq_mul_inv];exact div_le_div_of_nonneg_left hh.le hw hw'
  have pw := hw.trans_le hw'
  have up := hp.trans_le ha
  have lp : 0 ≤ L := nonneg_of_mul_nonneg_left ((abs_nonneg d).trans hd) (by positivity)
  have b : d^2 ≤ L^2*h^2 := by
    have q := pow_le_pow_left₀ (abs_nonneg d) hd 2
    rw [sq_abs,mul_pow,← pow_mul] at q
    exact q.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hh.le hu (by decide)) (sq_nonneg _))
  have c : |d|^3 ≤ L^3*h^3 := by
    have q := pow_le_pow_left₀ (abs_nonneg d) hd 3
    rw [mul_pow,← pow_mul] at q
    exact q.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hh.le hu (by decide)) (by positivity))
  constructor
  · have u := mul_le_mul (pow_le_pow_left₀ (by positivity) sc 2) ha hp.le (by positivity)
    unfold moveVar
    rw [mul_pow] at u
    linarith only [b,u]
  · have u := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) sc 3) hm
    unfold moveThird
    rw [mul_pow] at u
    linarith only [c,u]

theorem moving_variance (hh : 0 < h) (hw : 0 < w) (hw' : w ≤ w')
    (ha : α ≤ a) (hp : 0 < α) (d : ℝ) :
    w'⁻¹^2*α*h^2 ≤ d^2+(h/w)^2*a := by
  have e := pow_le_pow_left₀ (show 0 ≤ h/w' by have := hw.trans_le hw';positivity)
    (div_le_div_of_nonneg_left hh.le hw hw') 2
  rw [div_eq_mul_inv h w',mul_pow] at e
  have y := mul_le_mul e ha hp.le (sq_nonneg _)
  linarith only [y,sq_nonneg d]

#print axioms moving_moments
#print axioms moving_variance
end AiryODE
