import RepresentationWindow

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! The only cost still depending on the particular n is the
number of preliminary tuples leading to a thin final row. -/

lemma repeat_small (lp : 0 < L) (le : (k:ℝ)^2 ≤ δ*L) :
    repeats L k ≤ δ*(L:ℝ)^k := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<L)
  exact (repeat_cost L k).trans ((mul_le_mul_of_nonneg_right le (by positivity)).trans_eq
    (by ring))

theorem accuracy (t : Tail r B δ) (many : r ≤ m)
    (rp : 0 < R) (small : 1/(R:ℝ) ≤ δ) (dp : 0 < δ) (per : cycle B T)
    (odd : Odd n) (prep : Ready m T R (Nat.log 2 n) δ)
    (bd : bills B (cutLength m T (Nat.log 2 n)) m n δ ≤
      δ*(cutLength m T (Nat.log 2 n):ℝ)^m) :
    |actual (m+1) n - model B T (m+1) n| ≤ 12*δ := by
  let H := Nat.log 2 n
  let L := cutLength m T H
  have lp : 0 < L := lt_of_lt_of_le (by positivity) prep.big
  have lh : L ≤ H := cut_small ..
  have hp := lp.trans_le lh
  have dv : T ∣ L := dvd_mul_right _ _
  have win := room_for_all odd.pos prep
  have cmp := compare B odd win
  have gap := total_gap lh (m+1) (represents n)
  have tail := costs t many rp small dp prep.big win bd
  have err := repeat_small lp prep.collisions
  have range := model_range per.1 B (m+1) n
  have eq := full_cycle per dv (m+1) n
  rw [actual_eq]
  refine normalize (U:=(L:ℝ)^(m+1)) dp (by positivity : 0 < (H:ℝ)^(m+1))
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast lh) _) range.1 range.2
    (cutoff_cost hp prep.trim) ?_ ?_
  · rw [← eq]
    exact gap.2.trans (add_le_add (below ..) le_rfl)
  rw [← eq]
  exact cmp.trans (by
    rw [add_assoc]
    apply add_le_add gap.1
    exact (add_le_add err tail).trans_eq (by ring))

end
end Representation
