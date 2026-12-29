import Rigidity.DepthNumbers

namespace Rigidity
open Finset Real

theorem fastTerms_eq (x y n : ℕ) : fastTerms x y n = ∑ i ∈ range n, atanhFloor x y i := by
  induction n with
  | zero => simp [fastTerms]
  | succ n ih => rw [fastTerms, ih, sum_range_succ]

theorem blockLog_bounds (n : ℕ) (hn : 0 < n) :
    (logFloor n : ℝ) ≤ 10^16 * log n ∧ 10^16 * log n ≤ (logCeil n : ℝ) := by
  simpa only [logCeil,logFloor,scaledLogHi,scaledLogLo,atanhLow,fastTerms_eq] using
    integer_log_bounds (Nat.log2_self_le hn.ne') Nat.lt_log2_self

theorem fairBit_lower : (coinLower : ℝ) / entropyUnits ≤ log 2 := by
  have h := (atanh_bounds (x := 1) (y := 3) (by decide) (by decide)).1
  norm_num [atanhLow] at h
  have he : (0:ℝ) < treeDen := by norm_num [treeDen]
  unfold coinLower entropyUnits
  rw [fastTerms_eq]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left h he.le using 1
  ring

theorem triLower_sound {p : ℕ} (hp : 0 < p) (hl : p < treeDen) :
    let P := (p:ℝ) / treeDen
    (triLower p : ℝ) / entropyUnits ≤ -P * log P - (1-P) * log ((1-P)/2) := by
  have ht := blockLog_bounds treeDen (hp.trans hl)
  have h2 := blockLog_bounds (2*treeDen)
    (Nat.mul_pos (by decide) (hp.trans hl))
  have hb := blockLog_bounds p hp
  have hd := blockLog_bounds (treeDen-p) (Nat.sub_pos_of_lt hl)
  have hx := entropy_lower hp hl ht.1 hb.2 h2.1 hd.2
  dsimp only at hx ⊢
  rw [triLower,ite_eq_right (by simp [hp.ne'])]
  by_cases hc : p*logCeil p+(treeDen-p)*logCeil (treeDen-p) ≤
      p*logFloor treeDen+(treeDen-p)*logFloor (2*treeDen)
  · rw [Nat.cast_sub hc]
    unfold entropyUnits
    push_cast [Nat.cast_sub hl.le]
    convert hx using 2 <;> ring
  rw [Nat.sub_eq_zero_of_le (not_le.mp hc).le, Nat.cast_zero,zero_div]
  have hn : (0:ℝ) < treeDen := by exact_mod_cast hp.trans hl
  have ho : (p:ℝ)/treeDen < 1 := (div_lt_one hn).mpr (by exact_mod_cast hl)
  have hh : (0:ℝ) < (p:ℝ)/treeDen := by positivity
  apply sub_nonneg.mpr
  exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ho.le)
    (log_nonpos (by linarith) (by linarith))).trans
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hh.le) (log_nonpos hh.le ho.le))

end Rigidity
