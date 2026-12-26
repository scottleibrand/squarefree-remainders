import PairSieveStatement

/-! One scale R=X^(1/40) suffices throughout the large-V range.
The auxiliary primes will all lie between R² and 16R². -/
namespace PairSieve
open Finset Filter Real
open scoped Classical
noncomputable section

def scale (X : ℕ) : ℝ := (X:ℝ)^(1/40:ℝ)

theorem scale_pow (X n : ℕ) : scale X ^ n = (X:ℝ)^((n:ℝ)/40) := by
  unfold scale
  rw [← rpow_mul_natCast (by positivity)]
  congr 1
  ring

theorem scale_square (X : ℕ) : scale X ^ 2 = (X:ℝ)^(1/20:ℝ) := by
  rw [scale_pow]
  norm_num

structure Dimensions (R : ℝ) (V J : ℕ) : Prop where
  big : 2 ≤ R
  vp : 0 < V
  jp : 0 < J
  small : 16*R^2 < V
  width : (V:ℝ) ≤ R^15
  high : (J:ℝ) ≤ R^14
  area : (V:ℝ)*J ≤ R^27

theorem dimensions {X U V : ℕ} (big : 2 ≤ scale X) (vp : 0 < V) (vu : V ≤ U)
    (top : (U:ℝ) ≤ (X:ℝ)^(1-(5/8:ℝ))) (bot : (X:ℝ)^(5/8-3/10:ℝ) < V) :
    Dimensions (scale X) V (X/V^2) := by
  let R := scale X
  have ge : 1 ≤ R := by unfold R; linarith
  have rp : 0 < R := by linarith
  have e : R^40=(X:ℝ) := by unfold R; rw [scale_pow]; norm_num
  have vl : R^13 < V := by
    unfold R
    rw [scale_pow,show ((13:ℕ):ℝ)/40=5/8-3/10 by norm_num]
    exact bot
  have vh : (V:ℝ) ≤ R^15 := by
    unfold R
    rw [scale_pow,show ((15:ℕ):ℝ)/40=1-5/8 by norm_num]
    exact (Nat.cast_le.mpr vu).trans top
  have vp' : 0 < (V:ℝ) := by exact_mod_cast vp
  have jv : ((X/V^2:ℕ):ℝ)*(V:ℝ)^2 ≤ R^40 := by
    rw [e]
    exact_mod_cast Nat.div_mul_le_self X (V^2)
  refine ⟨big,vp,?_,?_,vh,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le (by positivity : 0 < V^2)).mpr
    change 1*V^2 ≤ X
    rw [one_mul]
    have vv : (V:ℝ)^2 ≤ X := by
      rw [← e]
      exact (pow_le_pow_left₀ vp'.le vh 2).trans (by
        rw [← pow_mul]
        exact pow_le_pow_right₀ ge (by decide))
    exact_mod_cast vv
  · apply lt_of_le_of_lt _ vl
    have lo : 16 ≤ R^11 := (by norm_num : (16:ℝ) ≤ 2^11).trans
      (pow_le_pow_left₀ (by norm_num) big 11)
    exact (mul_le_mul_of_nonneg_right lo (sq_nonneg R)).trans_eq (by ring)
  · apply le_of_mul_le_mul_right _ (show 0 < R^26 by positivity)
    have v2 : R^26 ≤ (V:ℝ)^2 := by
      apply le_trans _ (pow_le_pow_left₀ (by positivity) vl.le 2)
      rw [← pow_mul]
    exact ((mul_le_mul_of_nonneg_left v2 (by positivity : (0:ℝ) ≤ ↑(X/V^2:ℕ))).trans jv).trans_eq
      (by unfold R;ring)
  · apply le_of_mul_le_mul_right _ (show 0 < R^13 by positivity)
    exact (mul_le_mul_of_nonneg_left vl.le (by positivity : (0:ℝ) ≤ (V:ℝ)*(X/V^2:ℕ))).trans
      ((le_of_eq (by ring : (V:ℝ)*(X/V^2:ℕ)*V = (X/V^2:ℕ)*(V:ℝ)^2)).trans
        (jv.trans_eq (by unfold R;ring)))

end
end PairSieve
