import ArcShape
import AiryRaw

/-! Conditioning of the residual tests on the full rank interval.
The cube-root estimate holds even for a negative trial value. -/
noncomputable section
open Real Set
namespace AiryODE.Arc
open Poly AiryODE.Arc.Data

def den (x : ℝ) := (x-1)*shape x
def reciprocal (x : ℝ) := 1/den x
def amp (w : ℝ) := root3 (1/(2*w^2))
def density (x : ℝ) := amp (x*den x)
def trial (t : ℝ) := (point t-1)*smooth t

variable {x y t u v r : ℝ}

theorem range_den (h : x ∈ span) : 1/4 ≤ den x ∧ den x ≤ 2 := by
  have e := range_shape h
  unfold den
  constructor
  · have a : 1/2 ≤ x-1 := by linarith [h.1]
    linarith only [mul_le_mul a e.1 (by norm_num) (by linarith)]
  · linarith only [mul_le_mul (by linarith [h.2] : x-1 ≤ 1) e.2
      (by linarith [e.1]) zero_le_one]

theorem range_mass (h : x ∈ span) : 1/4 ≤ x*den x ∧ x*den x ≤ 4 := by
  have e := range_den h
  constructor
  · exact e.1.trans (le_mul_of_one_le_left (by linarith [e.1]) (by linarith [h.1]))
  · linarith only [mul_le_mul h.2 e.2 (by linarith [e.1]) (by norm_num)]

theorem trial_error (h : t ∈ Icc (0:ℝ) 1) :
    |trial t - den (point t)| ≤ 3*eps := by
  have a := point_span h
  rw [trial,den,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith [a.1],
    by linarith [a.2]⟩)).trans (smooth_error h)

theorem mass_error (h : t ∈ Icc (0:ℝ) 1) :
    |point t * trial t - point t * den (point t)| ≤ 6*eps := by
  have a := point_span h
  rw [← mul_sub,abs_mul,abs_of_pos (span_pos a).1]
  exact (mul_le_mul a.2 (trial_error h) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem amp_eq (h : 1/4 ≤ u) :
    0 < amp u ∧ amp u ≤ 2 ∧ 2*u^2*amp u^3 = 1 := by
  have p : 0 < u := by linarith
  have b : 0 < amp u := rpow_pos_of_pos (by positivity) _
  have a : 2*u^2*amp u^3 = 1 := by
    rw [amp,root3_pow (by positivity),mul_one_div_cancel (by positivity : 2*u^2 ≠ 0)]
  refine ⟨b,?_,a⟩
  by_contra! e
  have z := pow_lt_pow_left₀ e (by norm_num) (by decide : (3:ℕ) ≠ 0)
  have w : 1/8 ≤ 2*u^2 := by nlinarith
  linarith only [a,z,mul_le_mul_of_nonneg_right w (pow_nonneg b.le 3)]

theorem cube_gap (h : 1/4 ≤ u) (r : ℝ) :
    |r - amp u| ≤ 4*|2*u^2*r^3 - 1| := by
  obtain ⟨p,a,b⟩ := amp_eq h
  have z : 1 ≤ 2*(2*u^2*amp u^2) := by
    linarith only [b,mul_le_mul_of_nonneg_left a (show 0 ≤ 2*u^2*amp u^2 by positivity)]
  have c : 1 ≤ 4*(2*u^2*(r^2+r*amp u+amp u^2)) := by
    have w : amp u^2 ≤ 2*(r^2+r*amp u+amp u^2) := by
      nlinarith [sq_nonneg (r+amp u)]
    linarith only [z,mul_le_mul_of_nonneg_left w (sq_nonneg u)]
  rw [show 2*u^2*r^3-1 = 2*u^2*(r^2+r*amp u+amp u^2)*(r-amp u)
    by linarith only [b],abs_mul,← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) (c.trans (mul_le_mul_of_nonneg_left
    (le_abs_self _) (by norm_num)))

theorem area_error (h : t ∈ Icc (0:ℝ) 1) :
    |approx (jet I) q t - reciprocal (point t)| ≤ 40*eps := by
  have e := area_residual (unit h) qp ep areaCheck
  rw [Y_eq,eps_eq] at e
  have p := approx_cap (unit h) qp iBound
  norm_num at p
  let r := approx (jet I) q t
  let u := den (point t)
  change |trial t*r - 1| ≤ eps at e
  have a : |u*r - 1| ≤ 10*eps := by
    rw [show u*r-1=trial t*r-1-(trial t-u)*r by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith only [e,mul_le_mul (trial_error h) p (abs_nonneg _) (by have := eps_pos;positivity)]
  have b : 1/4 ≤ u := (range_den (point_span h)).1
  have pos : 0 < u := by linarith
  change |r-1/u| ≤ _
  have v := mul_le_mul_of_nonneg_right b (abs_nonneg (r-1/u))
  rw [← abs_of_pos pos,← abs_mul,abs_of_pos pos] at v
  rw [mul_sub,mul_one_div_cancel pos.ne'] at v
  linarith only [a,v]

theorem price_error (h : t ∈ Icc (0:ℝ) 1) :
    |approx (jet P) q t - density (point t)| ≤ 3500*eps := by
  let u := point t * den (point t)
  let v := point t * trial t
  let r := approx (jet P) q t
  obtain ⟨a,b⟩ := range_mass (point_span h)
  have e : |v-u| ≤ 6*eps := mass_error h
  have f : |v+u| ≤ 9 := by
    change u ≤ 4 at b
    change 1/4 ≤ u at a
    rw [abs_le] at e ⊢
    constructor <;> linarith only [e.1,e.2,a,b,eps_small]
  have er := price_residual (unit h) qp ep priceCheck
  rw [X_eq,Y_eq,eps_eq,mul_assoc (point t) (point t-1)] at er
  change |2*v^2*r^3 - 1| ≤ eps at er
  have rp : |r| ≤ 2 := by
    simpa only [Int.cast_ofNat] using approx_cap (unit h) qp pBound
  have hp := eps_pos
  have q₁ := mul_le_mul e f (abs_nonneg _) (by positivity)
  have q₂ := mul_le_mul q₁ (pow_le_pow_left₀ (abs_nonneg _) rp 3)
    (by positivity) (by positivity)
  apply (cube_gap a r).trans
  have w : |2*u^2*r^3 - 1| ≤ 865*eps := by
    rw [show 2*u^2*r^3-1=2*v^2*r^3-1-2*((v-u)*(v+u)*r^3) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,abs_mul,abs_pow]
    linarith only [er,q₂]
  change 4*|2*u^2*r^3-1| ≤ _
  linarith only [w,hp]

#print axioms range_den
#print axioms amp_eq
#print axioms cube_gap
#print axioms area_error
#print axioms price_error
end AiryODE.Arc
