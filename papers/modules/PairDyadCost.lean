import PairDyadBad

/-! The factor from two dyadic indices and the possible exceptional
prime divisors is uniformly absorbed in an arbitrary positive slack. -/
namespace PairDyad
open Real Finset Filter
open scoped Classical
noncomputable section

def cost (δ : ℝ) := 1/(δ*log 2)+1

theorem cost_pos {δ : ℝ} (dp : 0 < δ) : 0 < cost δ := by
  have h : 0 < log 2 := log_pos (by norm_num)
  unfold cost
  positivity

theorem level_bound {X : ℕ} {δ : ℝ} (xp : 1 ≤ X) (dp : 0 < δ) :
    (levels X:ℝ) ≤ cost δ * (X:ℝ)^δ := by
  have ge : (1:ℝ) ≤ X := by exact_mod_cast xp
  have h : 0 < log 2 := log_pos (by norm_num)
  have e : (2:ℝ)^Nat.log 2 X ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
  have bound := (log_le_log (by positivity) e).trans (log_le_rpow_div (by positivity) dp)
  rw [log_pow] at bound
  have f := (le_div_iff₀ h).mpr bound
  unfold cost levels
  push_cast
  calc
    _ ≤ (X:ℝ)^δ/δ/log 2+(X:ℝ)^δ := add_le_add f (one_le_rpow ge dp.le)
    _ = _ := by ring

theorem combine {X : ℕ} {C β ε : ℝ} (xp : 1 ≤ X) (cp : 0 < C) (lo : 1/2 ≤ β)
    (ep : 0 < ε) :
    (levels X:ℝ)^2 * (C*(X:ℝ)^(β+ε/2)) + 2*levels X*(X:ℝ)^(1-β) ≤
      (C+2)*(cost (ε/4))^2*(X:ℝ)^(β+ε) := by
  have ge : (1:ℝ) ≤ X := by exact_mod_cast xp
  have pos : (0:ℝ) < X := by exact_mod_cast xp
  have lp : (1:ℝ) ≤ levels X := by exact_mod_cast (show 1 ≤ levels X by unfold levels; omega)
  have l2 : (levels X:ℝ) ≤ (levels X:ℝ)^2 := by nlinarith
  have b2 := pow_le_pow_left₀ (show 0 ≤ (levels X:ℝ) by positivity)
    (level_bound xp (show 0 < ε/4 by positivity)) 2
  have r := rpow_le_rpow_of_exponent_le ge (show 1-β ≤ β+ε/2 by linarith)
  calc
    _ ≤ (levels X:ℝ)^2 * (C*(X:ℝ)^(β+ε/2)) + 2*(levels X:ℝ)^2*(X:ℝ)^(β+ε/2) :=
      add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left l2 (by norm_num)) r
        (by positivity) (by positivity))
    _ = (C+2)*(levels X:ℝ)^2*(X:ℝ)^(β+ε/2) := by ring
    _ ≤ (C+2)*(cost (ε/4)*(X:ℝ)^(ε/4))^2*(X:ℝ)^(β+ε/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b2 (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_pow, ← rpow_mul_natCast pos.le, ← mul_assoc, mul_assoc _ ((X:ℝ)^_),
        ← rpow_add pos]
      congr 2
      push_cast
      ring

end
end PairDyad
