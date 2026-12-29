import Rigidity.SharpPrecision
import Rigidity.Separation

namespace Rigidity
open Real

theorem precise_exp_one :
    27182818284590452353/10^19 < exp 1 ∧
    exp 1 < 27182818284590452354/10^19 := by
  have ht := precise_two
  rw [div_one] at ht
  constructor
  · rw [← log_lt_log_iff (by norm_num) (exp_pos _), log_exp,
      show (27182818284590452353:ℝ)/10^19 = 27182818284590452353/20000000000000000000 * 2 by norm_num,
      log_mul (by norm_num) (by norm_num)]
    linarith [precise_eLo.2]
  · rw [← log_lt_log_iff (exp_pos _) (by norm_num), log_exp,
      show (27182818284590452354:ℝ)/10^19 = 13591409142295226177/10000000000000000000 * 2 by norm_num,
      log_mul (by norm_num) (by norm_num)]
    linarith [precise_eHi.1]

theorem precise_q :
    15182232594702720041 / 10^20 < log (2/(exp 1-1)) ∧
    log (2/(exp 1-1)) < 15182232594702720048 / 10^20 := by
  have hp : 0 < exp 1-1 := by linarith [precise_exp_one.1]
  have h₁ : log (10000000000000000000/8591409142295226177) < log (2/(exp 1-1)) := by
    apply log_lt_log (by norm_num)
    rw [lt_div_iff₀ hp]
    linarith [precise_exp_one.2]
  have h₂ : log (2/(exp 1-1)) < log (20000000000000000000/17182818284590452353) := by
    apply log_lt_log (by positivity)
    rw [div_lt_iff₀ hp]
    linarith [precise_exp_one.1]
  constructor <;> linarith [precise_qLo.1,precise_qHi.2]

theorem precise_cost_three :
    2670655357036464272/10^18 < log (3/2)/log (2/(exp 1-1)) ∧
    log (3/2)/log (2/(exp 1-1)) < 2670655357036464276/10^18 := by
  have hp : 0 < log (2/(exp 1-1)) := by linarith [precise_q.1]
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith [precise_q.1,precise_q.2,precise_half.1,precise_half.2]

theorem sharpFactor_interval :
    246837906480041923/10^16 < sharpFactor ∧
    sharpFactor < 246837906480041924/10^16 := by
  have ht := precise_two
  rw [div_one] at ht
  have ht₃ : log 3 = log (3/2) + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have ht₇ : log (7/3) = log (7/6) + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have hp : 0 < 1 - log (7/3) := by linarith [precise_sixth.2]
  rw [sharpFactor,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith [precise_cost_three.1,precise_cost_three.2,
    precise_half.1,precise_half.2,precise_sixth.1,precise_sixth.2]

end Rigidity
