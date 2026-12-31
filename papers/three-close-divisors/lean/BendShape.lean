import BendBallot
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! A uniform finite-size comparison. No local limit theorem is assumed. -/
noncomputable section
open Real MeasureTheory Set Stirling
namespace AiryODE.Bend
variable {s y t : ℝ} {m : ℕ}

theorem ordered_eq (hs : 0 < s) (hy : 0 ≤ y) (n : ℕ) :
    ordered s n y =
      (y+s)*((n+1:ℕ):ℝ) * ((((n+1:ℕ):ℝ)*s+y)^(n+1)) /
        ((n+1).factorial * (((n+1:ℕ):ℝ)*s+y)^2) := by
  cases n with
  | zero =>
    rw [ordered]
    norm_num
    field_simp
    ring
  | succ k =>
    rw [ordered,Nat.factorial_succ (k+1),Nat.cast_mul,pow_succ _ (k+1),pow_succ _ k]
    simp only [Nat.cast_succ,show (k:ℝ)+1+1=k+2 by ring]
    field_simp

def profile (m : ℕ) (t : ℝ) := exp ((m:ℝ)*(log (1+t)-t))

theorem poisson (hm : 0 < m) (ht : 0 ≤ t) :
    ((m:ℝ)*(1+t))^m * exp (-(m*(1+t))) / m.factorial =
      profile m t / (√(2*m)*stirlingSeq m) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hq : 0 < 1+t := by linarith
  have e : profile m t = (1+t)^m * exp (-(m*(1+t))) * (exp 1)^m := by
    rw [profile,show (m:ℝ)*(log (1+t)-t) =
      ((m:ℝ)*log (1+t)+(-(m*(1+t))))+(m:ℝ)*1 by ring,exp_add,exp_add,
      exp_nat_mul,exp_log hq,exp_nat_mul]
  rw [e,stirlingSeq,div_pow,mul_pow]
  field_simp

theorem shape_aux (hs : 0 < s) (hy : 0 ≤ y) (hm : 0 < m) :
    (y+s)*(m:ℝ)*((m:ℝ)*s+y)^m/(m.factorial*((m:ℝ)*s+y)^2) *
        ((s⁻¹)^m * exp (-(s⁻¹*((m:ℝ)*s+y)))) =
      (y+s)/(s^2*m*√(2*m)*stirlingSeq m) *
        (profile m (y/(m*s))/(1+y/(m*s))^2) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have e : (m:ℝ)*(1+y/(m*s)) = s⁻¹*((m:ℝ)*s+y) := by field_simp
  have r := poisson hm (show 0 ≤ y/(m*s) by positivity)
  rw [e,mul_pow] at r
  rw [show (y+s)/(s^2*m*√(2*m)*stirlingSeq m) *
      (profile m (y/(m*s))/(1+y/(m*s))^2) =
      ((y+s)*m/((m:ℝ)*s+y)^2)*(profile m (y/(m*s))/(√(2*m)*stirlingSeq m)) by
        field_simp,← r]
  field_simp

theorem shape (hs : 0 < s) (hy : 0 ≤ y) (n : ℕ) :
    entrance s n y =
      (y+s)/(s^2*((n+1:ℕ):ℝ)*√(2*((n+1:ℕ):ℝ))*stirlingSeq (n+1)) *
      (profile (n+1) (y/(((n+1:ℕ):ℝ)*s))/(1+y/(((n+1:ℕ):ℝ)*s))^2) := by
  rw [entrance,ordered_eq hs hy,← Nat.cast_succ]
  exact shape_aux hs hy (Nat.succ_pos n)

#print axioms poisson
#print axioms shape
end AiryODE.Bend

namespace AiryODE.Bend
variable {s y t : ℝ} {m : ℕ}

theorem profile_upper (ht : 0 ≤ t) (m : ℕ) :
    profile m t / (1+t)^2 ≤ 1 := by
  have e : log (1+t) ≤ t := by linarith [log_le_sub_one_of_pos (by linarith : 0 < 1+t)]
  rw [profile, div_le_iff₀ (by positivity),one_mul]
  refine (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg _) (sub_nonpos.mpr e))).trans ?_
  nlinarith

theorem profile_lower (ht : 0 ≤ t) (hm : 0 < m) (h : (m:ℝ)*t^2 ≤ 1) :
    exp (-1)/4 ≤ profile m t / (1+t)^2 := by
  have e : t-t^2 ≤ log (1+t) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by linarith))
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [pow_nonneg ht 3]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ts : t^2 ≤ 1 := (le_mul_of_one_le_left (sq_nonneg t) hm').trans h
  unfold profile
  refine div_le_div₀ (by positivity) (exp_le_exp.mpr ?_) (by positivity) (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg m)]

theorem profile_window (hs : 0 < s) (hy : 0 ≤ y) (hm : 0 < m)
    (h : y^2 ≤ (m:ℝ)*s^2) :
    exp (-1)/4 ≤ profile m (y/(m*s)) / (1+y/(m*s))^2 := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  apply profile_lower (by positivity) hm
  field_simp
  exact h

def scale (m : ℕ) := (m:ℝ)*√(m:ℝ)

theorem scale_pos (hm : 0 < m) : 0 < scale m := by
  unfold scale
  positivity

theorem scale_sq (m : ℕ) : scale m ^ 2 = (m:ℝ)^3 := by
  rw [scale,mul_pow,sq_sqrt (by positivity)]
  ring

theorem den_bounds (hs : 0 < s) (hm : 0 < m) :
    s^2*scale m*(√2*√π) ≤ s^2*m*√(2*m)*stirlingSeq m ∧
      s^2*m*√(2*m)*stirlingSeq m ≤ s^2*scale m*exp 1 := by
  rw [scale,Real.sqrt_mul (by norm_num)]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (sqrt_pi_le_stirlingSeq hm.ne')
      (by positivity))
    exact le_of_eq (by ring)
  have e : stirlingSeq m ≤ exp 1/√2 := by
    rw [← stirlingSeq_one]
    cases m with
    | zero => contradiction
    | succ k => exact stirlingSeq'_antitone (Nat.zero_le k)
  refine (mul_le_mul_of_nonneg_left e (by positivity)).trans (le_of_eq ?_)
  field_simp

#print axioms profile_upper
#print axioms profile_window
#print axioms den_bounds
end AiryODE.Bend

namespace AiryODE.Bend
variable {s a b y : ℝ}

def floorCost (b : ℝ) := exp (-1)/(4*b^2*exp 1)
def capCost (a : ℝ) := 1/(a^2*(√2*√π))

theorem floorCost_pos (hb : 0 < b) : 0 < floorCost b := by
  unfold floorCost
  positivity

theorem capCost_pos (ha : 0 < a) : 0 < capCost a := by
  unfold capCost
  positivity

theorem entrance_lower (hs : 0 < s) (hb : s ≤ b) (hy : 0 ≤ y) (n : ℕ)
    (h : y^2 ≤ ((n+1:ℕ):ℝ)*s^2) :
    floorCost b * (y+s) / scale (n+1) ≤ entrance s n y := by
  have hp := scale_pos (Nat.succ_pos n)
  have bp := hs.trans_le hb
  have ht := stirlingSeq'_pos n
  rw [shape hs hy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (profile_window hs hy (Nat.succ_pos n) h)
    (by positivity))
  have e := (den_bounds hs (Nat.succ_pos n)).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hb 2) hp.le) (exp_pos 1).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ y+s) (by positivity) e) (by positivity))
  unfold floorCost
  exact le_of_eq (by field_simp)

theorem entrance_upper (ha : 0 < a) (hs : a ≤ s) (hy : 0 ≤ y) (n : ℕ) :
    entrance s n y ≤ capCost a * (y+s) / scale (n+1) := by
  have sp := ha.trans_le hs
  have hp := scale_pos (Nat.succ_pos n)
  have ht := stirlingSeq'_pos n
  rw [shape sp hy]
  refine (mul_le_mul_of_nonneg_left (profile_upper (by positivity) (n+1))
    (by positivity)).trans ?_
  rw [mul_one]
  have e := le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hs 2) hp.le) (by positivity))
    (den_bounds sp (Nat.succ_pos n)).1
  refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ y+s) (by positivity) e).trans ?_
  unfold capCost
  exact le_of_eq (by field_simp)

#print axioms entrance_lower
#print axioms entrance_upper
end AiryODE.Bend
