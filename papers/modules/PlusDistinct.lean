import PlusOrders
import PowerGrowing

/-! When only a small fraction of positions is missing, discarding
repeated or unavailable exponents costs little, even after normalization. -/
namespace PlusRow
open Finset Representation Spread BinaryLayer Real
noncomputable section
variable {H j k y : ℕ} {s : Finset ℕ} {η : ℝ}

lemma change_scale {c U V A T : ℝ} (small : η ≤ 1/2) (ep : 0 ≤ η)
    (range : 0 ≤ c ∧ c ≤ 1) (pos : 0 ≤ U)
    (err : |A-c*U| ≤ η*U) (loss : 0 ≤ A-T ∧ A-T ≤ U-V)
    (close : U-V ≤ η*U) : |T-c*V| ≤ 4*η*V := by
  have le : U ≤ 2*V := by linarith only [close,mul_le_mul_of_nonneg_right small pos]
  have d := mul_le_mul_of_nonneg_left le ep
  have lo := mul_nonneg range.1 (loss.1.trans loss.2)
  have hi := mul_le_of_le_one_left (loss.1.trans loss.2) range.2
  rw [abs_le] at err ⊢
  constructor <;> linarith only [err,loss,d,lo,hi,close]

theorem distinct (hp : 0 < H) (small : η ≤ 1/2) (ep : 0 < η)
    (cap : (j:ℝ)*((H:ℝ)-k) ≤ η*H) (sub : s ⊆ slots H) (len : s.card = k+j)
    (err : |total H j (win y) - (8/π^2)*(H:ℝ)^j| ≤ η*(H:ℝ)^j) :
    |size (subs j y s) - (8/π^2)*(s.card.choose j:ℝ)| ≤ 4*η*s.card.choose j := by
  have low : k^j ≤ s.card.descFactorial j := by
    apply le_trans _ (Nat.pow_sub_le_descFactorial ..)
    exact Nat.pow_le_pow_left (by omega) j
  have close : (H:ℝ)^j-(s.card.descFactorial j:ℝ) ≤ η*(H:ℝ)^j :=
    (sub_le_sub_left (by exact_mod_cast low : (k:ℝ)^j ≤ _) _).trans (cutoff_cost hp cap)
  have c := change_scale small ep.le PowerCounts.constant_unit (by positivity) err
    (restrict sub j y) close
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at c
  apply le_of_mul_le_mul_left _ (show 0 < (j.factorial:ℝ) by positivity)
  rw [← abs_of_pos (show 0 < (j.factorial:ℝ) by positivity),← abs_mul,mul_sub,mul_left_comm _ (8/π^2),
    abs_of_pos (show 0 < (j.factorial:ℝ) by positivity),mul_left_comm _ (4*η)]
  exact c

#print axioms distinct
end
end PlusRow
