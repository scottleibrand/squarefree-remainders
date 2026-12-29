import Rigidity.FGK
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A three-term obstruction for FGK (1.1), using rational comparisons. -/
namespace Rigidity
open Filter Real
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem fgkSeq_bounds {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1/3)) (n : ℕ) :
    2 ≤ fgkSeq x n ∧ fgkSeq x n ≤ fgkSeq x (n+1) ∧
    fgkSeq x (n+1) ≤ fgkSeq x n ^ 2 := by
  induction n with
  | zero =>
    have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show x ≤ 1 by linarith [hx.2])
    rw [rpow_one] at h
    simp only [fgkSeq]
    refine ⟨le_rfl, le_add_of_nonneg_right (by positivity), ?_⟩
    linarith
  | succ n ih =>
    obtain ⟨ha,hab,hs⟩ := ih
    have hb := ha.trans hab
    have hu := rpow_le_rpow (by positivity) hs hx.1
    have he : fgkSeq x n ^ (2*x) = (fgkSeq x n ^ 2) ^ x := by
      simpa using rpow_natCast_mul (show 0 ≤ fgkSeq x n by linarith) 2 x
    have hl := rpow_le_rpow_of_exponent_le (show 1 ≤ fgkSeq x n by linarith)
      (show 2*x ≤ 1 by linarith [hx.2])
    rw [rpow_one] at hl
    have hp := rpow_nonneg (show 0 ≤ fgkSeq x (n+1) by linarith) x
    change 2 ≤ fgkSeq x (n+1) ∧ fgkSeq x (n+1) ≤ fgkSeq x (n+2) ∧ _
    rw [fgkSeq.eq_3]
    refine ⟨hb, ?_, ?_⟩
    · nlinarith
    · linarith

theorem root_log_third {x : ℝ} (hx : rootEquation x) :
    2 / (1 - x/2) ≤ log (fgkSeq x 2) := by
  have h : 1 / (1 - x/2) ≤ log (fgkSeq x 2) / 2 := by
    apply le_of_tendsto hx.2
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hnext := fgkSeq_bounds hx.1 (n+1)
      have hm := log_le_log (by linarith [hnext.1,hnext.2.1] : 0 < fgkSeq x (n+1+1)) hnext.2.2
      rw [log_pow] at hm
      norm_num at hm
      refine le_trans ?_ ih
      rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ 2^n)]
  rw [show (2 : ℝ) / (1 - x/2) = 2 * (1 / (1 - x/2)) by ring]
  linarith

private theorem tangent {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    log u ≤ log v + (u-v)/v := by
  have h := log_le_sub_one_of_pos (div_pos hu hv)
  rw [log_div hu.ne' hv.ne'] at h
  rw [sub_div, div_self hv.ne']
  linarith

private theorem power_base (b : ℝ) (hb : 0 < b) (v : ℝ) (_hv : 0 < v)
    (h : b^141 < v^500) : (0.282 : ℝ) * log b < log v := by
  have hh := log_lt_log (by positivity) h
  rw [log_pow, log_pow] at hh
  norm_num at hh
  linarith

private theorem power_increment {a b d M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 ≤ d) (h : log a ≤ log b + d) (hm : a ≤ M) : a ≤ b + M*d := by
  have he := tangent hb ha
  have hi : -(d) ≤ (b-a)/a := by linarith
  rw [le_div_iff₀ ha] at hi
  nlinarith

private theorem cube_bound {x a : ℝ} (hx : x ≤ 1/3) (ha : 1 ≤ a) :
    (a^x)^3 ≤ a := by
  rw [← rpow_mul_natCast (show 0 ≤ a by linarith)]
  have hp := rpow_le_rpow_of_exponent_le ha
    (show x * (↑(3:ℕ) : ℝ) ≤ 1 by norm_num; linarith)
  rwa [rpow_one] at hp

theorem root_lt_282 {x : ℝ} (hx : rootEquation x) : x < 0.282 := by
  by_contra! h
  set d := x - 0.282 with hd
  have hd0 : 0 ≤ d := by linarith
  have hx1 := hx.1.2
  set u := (2 : ℝ)^x with hu
  have up : 0 < u := by rw [hu]; positivity
  have uc : u ≤ 1.4 := by
    have h3 : u^3 ≤ 2 := cube_bound hx1 (by norm_num)
    by_contra! hh
    have hh' := pow_lt_pow_left₀ hh (by norm_num) (by decide : (3:ℕ) ≠ 0)
    linarith
  have ub : u ≤ 1.216 + d := by
    have h0 := power_base 2 (by norm_num) 1.216 (by norm_num) (by norm_num)
    have hu' : log u ≤ log 1.216 + 0.7*d := by
      rw [hu, log_rpow (by norm_num)]
      rw [show x = 0.282 + d by linarith]
      linarith [mul_le_mul_of_nonneg_right log_two_lt_d9.le hd0]
    linarith [power_increment up (by norm_num) (by positivity) hu' uc]
  have vp : 0 < 2 + u := by positivity
  have vc : (2 + u)^x ≤ 2 := by
    have h3 : ((2 + u)^x)^3 ≤ 2 + u := cube_bound hx1 (by linarith)
    by_contra! hh
    have hh' := pow_lt_pow_left₀ hh (by norm_num) (by decide : (3:ℕ) ≠ 0)
    linarith
  have vb : (2 + u)^x ≤ 1.391 + 3*d := by
    have h0 := power_base 3.216 (by norm_num) 1.391 (by norm_num) (by norm_num)
    have hp : log 3.216 < 1.3 := by
      linarith [tangent (by norm_num : (0:ℝ) < 3.216) (by norm_num : (0:ℝ) < 3),
        log_three_lt_d9]
    have hz : log (2+u) ≤ log 3.216 + 0.4*d := by
      have hh := tangent vp (by norm_num : (0:ℝ) < 3.216)
      norm_num at hh
      linarith
    have hl : log ((2+u)^x) ≤ log 1.391 + 1.5*d := by
      rw [log_rpow vp]
      nlinarith [mul_le_mul_of_nonneg_left hz hx.1.1,
        mul_le_mul_of_nonneg_right hp.le hd0,
        mul_le_mul_of_nonneg_right hx1 hd0]
    linarith [power_increment (by positivity) (by norm_num) (by positivity) hl vc]
  have third : fgkSeq x 2 ≤ 10.255 + 7*d := by
    have hh : (2:ℝ)^(2*x) = u^2 := by
      rw [mul_comm,hu]
      simpa using rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) x 2
    rw [show (2:ℕ) = 0+2 by rfl, fgkSeq.eq_3]
    simp only [fgkSeq, hh, ← hu]
    linarith
  have tl := tangent (show 0 < fgkSeq x 2 by linarith [(fgkSeq_bounds hx.1 2).1])
    (by norm_num : (0:ℝ) < 10)
  have ten : log 10 < 2.30259 := by
    rw [log_ten_eq]
    linarith [log_two_lt_d9, log_five_lt_d9]
  have hv : log (fgkSeq x 2) < 2.3281 + 0.7*d := by linarith
  have hfinal : 2.3281 + 0.7*d < 2 / (1 - x/2) := by
    rw [lt_div_iff₀ (by linarith : 0 < 1-x/2)]
    nlinarith [sq_nonneg d, congrArg (fun t : ℝ => t*d) hd]
  exact (lt_irrefl _ ((root_log_third hx).trans_lt (hv.trans hfinal)))

theorem eta_lt_354 {x : ℝ} (hx : rootEquation x) : etaFGK x < 0.354 := by
  have hr := root_lt_282 hx
  rcases hx.1.1.eq_or_lt with h | h
  · rw [← h]
    norm_num [etaFGK]
  have hl : (2:ℝ)^500 < (2/0.282 : ℝ)^177 := by norm_num
  have hl' := log_lt_log (by positivity) hl
  rw [log_pow, log_pow] at hl'
  norm_num at hl'
  have hm := log_le_log (by norm_num : 0 < (2:ℝ)/0.282)
    (div_le_div_of_nonneg_left (by norm_num) h hr.le)
  unfold etaFGK
  rw [div_lt_iff₀ (log_pos ((lt_div_iff₀ h).2 (by linarith)))]
  linarith

end Rigidity
