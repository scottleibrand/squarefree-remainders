import SmoothFinite

namespace Protected.Moment
open Finset Real Filter
noncomputable section

lemma choose_price {r : ℝ} (rp : 0 < r) (lt : r < 1) :
    ∀ᶠ y : ℕ in atTop, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1/2 ∧ s*log y = r*log (log y) ∧
      4 * exp (s * log y) * (4 + 8*log (2*log y)) ≤ log y := by
  filter_upwards [ll.eventually (suppress _ lt 80), ll.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 2] with y h one hy
  have l := log_pos (Nat.one_lt_cast.mpr hy : (1:ℝ) < y)
  let t := log (log y)
  have t1 : 1 ≤ t := one
  rw [exp_log l] at h
  have base : 80*t^2 ≤ log y := by
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ 80*t^2)
      (one_le_exp_iff.mpr (mul_nonneg rp.le (by linarith : 0 ≤ t)))).trans h
  have rt : 0 ≤ r*t := mul_nonneg rp.le (by linarith)
  have hal : r*t/log y ≤ 1/2 := by
    rw [div_le_iff₀ l]
    nlinarith
  refine ⟨r*t/log y,div_nonneg rt l.le,hal,div_mul_cancel₀ _ l.ne',?_⟩
  rw [div_mul_cancel₀ _ l.ne',log_mul (by norm_num) l.ne',mul_comm (4:ℝ) (exp _), mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) h
  dsimp [t] at *
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma small_smooth {A c : ℝ} (pc : 0 < c) (ca : c < A) :
    ∀ᶠ y : ℕ in atTop, ∀ z : ℕ, A*(log y)^2 ≤ log z →
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1/2 ∧
        y*quota s y z ≤ exp (-(c*log (log y))*log y) := by
  have ap := pc.trans ca
  obtain ⟨r,lr,hr⟩ := exists_between ((div_lt_one ap).mpr ca)
  have pr := lt_trans (div_pos pc ap) lr
  have g := sub_pos.mpr ((div_lt_iff₀ ap).mp lr)
  filter_upwards [choose_price pr hr, ll.eventually (eventually_ge_atTop (2/(r*A-c))),
    eventually_ge_atTop 2] with y h t y2
  intro z big
  obtain ⟨s,sp,ss,eq,u⟩ := h
  have py : (1:ℝ) < y := Nat.one_lt_cast.mpr y2
  have lp := log_pos py
  have yl := (div_le_iff₀ g).mp t
  have calc1 : s * (A * (log y)^2) = (r*log (log y)) * (A * log y) := by rw [←eq]; ring
  have calc2 := mul_le_mul_of_nonneg_left big sp
  rw [calc1] at calc2
  refine ⟨s,sp,ss,?_⟩
  rw [quota,←Real.log_le_log_iff (by positivity) (exp_pos _),log_mul (by linarith : (y:ℝ) ≠ 0)
    (exp_pos _).ne',log_exp,log_exp]
  linarith [mul_le_mul_of_nonneg_right yl lp.le]

#print axioms small_smooth
end
end Protected.Moment
