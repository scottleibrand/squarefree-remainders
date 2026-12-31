import AiryAdjoint

/-! A second, rational test. Its relative second-order Taylor cost is bounded
everywhere, and strictly negative near the killing boundary. -/
noncomputable section
open Real Set MeasureTheory
namespace AiryODE

def gauge (B t : ℝ) := (1+B*t^2)⁻¹
def linearTerm (B t : ℝ) := -2*B*t*gauge B t
def remTerm (B t u : ℝ) :=
  B^2*(2*t+u)^2 / ((1+B*t^2)*(1+B*(t+u)^2))

variable {B : ℝ}

theorem gauge_pos (hb : 0 < B) (t : ℝ) : 0 < gauge B t := by unfold gauge; positivity
theorem gauge_le (hb : 0 < B) (t : ℝ) : gauge B t ≤ 1 := by
  unfold gauge
  exact inv_le_one_of_one_le₀ (by linarith [mul_nonneg hb.le (sq_nonneg t)])

theorem gauge_id (hb : 0 < B) (t u : ℝ) :
    gauge B (t+u) = gauge B t *
      (1+linearTerm B t*u+(-B*gauge B t+remTerm B t u)*u^2) := by
  have a : 0 < 1+B*t^2 := by positivity
  have b : 0 < 1+B*(t+u)^2 := by positivity
  unfold linearTerm remTerm gauge
  field_simp
  ring

theorem rem_le (hb : 0 < B) (t u : ℝ) : remTerm B t u ≤ 2*B := by
  apply (div_le_iff₀ (by positivity : 0 < (1+B*t^2)*(1+B*(t+u)^2))).mpr
  linarith only [hb,mul_nonneg (sq_nonneg B) (sq_nonneg u),
    mul_nonneg (show 0 ≤ B^3*t^2 by positivity) (sq_nonneg (t+u))]

theorem rem_local (hB : 1 ≤ B) (t u : ℝ) :
    remTerm B t u ≤ 8*B^2*t^2 + 2*B^2*|u| := by
  have hb := zero_lt_one.trans_le hB
  rcases le_total |u| 1 with hu|hu
  · have a := one_le_mul_of_one_le_of_one_le
      (show 1 ≤ 1+B*t^2 by simp;positivity)
      (show 1 ≤ 1+B*(t+u)^2 by simp;positivity)
    refine (div_le_self (by positivity) a).trans ?_
    have b : u^2 ≤ |u| := by nlinarith [sq_abs u,abs_nonneg u]
    linarith only [mul_nonneg (sq_nonneg B) (sq_nonneg (2*t-u)),
      mul_le_mul_of_nonneg_left b (sq_nonneg B)]
  · refine (rem_le hb t u).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hB hb.le,
      mul_le_mul_of_nonneg_left hu (sq_nonneg B),mul_nonneg (sq_nonneg B) (sq_nonneg t)]

theorem gauge_global (hb : 0 < B) (t u : ℝ) :
    gauge B (t+u) ≤ gauge B t * (1+linearTerm B t*u+2*B*u^2) := by
  rw [gauge_id hb]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ((add_le_of_nonpos_left
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (gauge_pos hb t).le)).trans
      (rem_le hb t u)) (sq_nonneg _))) (gauge_pos hb t).le

theorem gauge_local (hB : 1 ≤ B) (t u : ℝ) :
    gauge B (t+u) ≤ gauge B t *
      (1+linearTerm B t*u+(-B+9*B^2*t^2)*u^2+2*B^2*|u|^3) := by
  have hb := zero_lt_one.trans_le hB
  have a : -B*gauge B t ≤ -B+B^2*t^2 := by
    rw [gauge,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith only [show 0 ≤ B^3*t^4 by positivity]
  rw [gauge_id hb]
  apply mul_le_mul_of_nonneg_left _ (gauge_pos hb t).le
  have e : |u|^3 = |u| * u^2 := by rw [pow_succ,sq_abs,mul_comm]
  rw [e]
  linarith only [mul_le_mul_of_nonneg_right (add_le_add a (rem_local hB t u)) (sq_nonneg u)]

#print axioms gauge_id
#print axioms gauge_global
#print axioms gauge_local
end AiryODE
