import Rigidity.SharpThree
import Rigidity.SharpBeta

/-! The exact separation ratio at the attaining arity. This computation
is independent of numerical enclosures and of the bound at other arities. -/
namespace Rigidity
open Real

theorem sharpThreeRatio : separationThreshold 3 / beta 3 = sharpFactor := by
  rw [sharpThree,sharpBetaThree,sharpFactor]
  have h : log 3 - 1 ≠ 0 := by linarith [log_three_gt_d9]
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc,mul_div_cancel_left₀ _ h]

end Rigidity
