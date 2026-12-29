import Continuity

/-! At ratios 5/2 and 5 the marginal surplus straddles zero. The
inequalities used here follow from (7/6)^5 < (3/2)^2 and
(23/20)^5 > 2. -/
namespace Ties
open Real
noncomputable section

variable {t x a : ℝ}

lemma gain_exp (ht : 0 < t) (x : ℝ) :
    exp (gain t x/t) = 1 + 2 / exp (x/t) := by
  rw [gain,soft,sub_div,mul_div_cancel_left₀ _ ht.ne',exp_sub,exp_log (by positivity)]
  field_simp
  ring

lemma small_edge (ha : 0 < a) (e : t = 5/2*a)
    (h : (log 3 - log 2)*a ≤ x) : gain t x ≤ t := by
  have ht : 0 < t := by rw [e]; positivity
  have logb := log_lt_log (by norm_num : (0:ℝ) < (7/6)^5)
    (by norm_num : (7/6:ℝ)^5 < (3/2)^2)
  rw [log_pow,log_pow,log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)] at logb
  norm_num at logb
  have v : 7/6 ≤ exp (x/t) := by
    rw [←log_le_log_iff (by norm_num) (exp_pos _),log_exp,le_div_iff₀ ht,e]
    linarith [mul_le_mul_of_nonneg_right logb.le ha.le]
  apply (div_le_one ht).mp
  rw [←exp_le_exp,gain_exp ht]
  exact (add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) < 7/6) v) 1).trans (by linarith [exp_one_gt_d9])

lemma large_edge (ha : 0 < a) (e : t = 5*a)
    (h : x ≤ log 2*a) : t ≤ gain t x := by
  have ht : 0 < t := by rw [e]; positivity
  have logb := log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < (23/20)^5)
  rw [log_pow] at logb
  norm_num at logb
  have v : exp (x/t) ≤ 23/20 := by
    rw [←log_le_log_iff (exp_pos _) (by norm_num),log_exp,div_le_iff₀ ht,e]
    linarith [mul_le_mul_of_nonneg_right logb.le ha.le]
  apply (one_le_div ht).mp
  rw [←exp_le_exp,gain_exp ht]
  exact le_trans (by linarith [exp_one_lt_d9] : exp 1 ≤ 1+2/(23/20))
    (add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (exp_pos _) v) 1)

#print axioms small_edge
#print axioms large_edge
end
end Ties
