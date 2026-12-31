import BendLedger
namespace TripleBend
open Real Filter TripleCount
open scoped Topology
noncomputable section

lemma shiftLog {d ρ ε : ℝ} (hd : 0 < d) (hr : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℝ, 0 ≤ k →
      5/6*log T - 5/6*log (k+1) ≤ ε*log T + radial T*d*|k-ρ*T| := by
  have a : 0 < d*ρ/2 := by positivity
  filter_upwards [radialLog.eventually (gt_mem_nhds a),
    (tendsto_log_atTop.const_mul_atTop he).eventually (eventually_ge_atTop (log (2/ρ))),
    eventually_ge_atTop (1:ℝ)] with T u v t
  intro k hk
  have tp := zero_lt_one.trans_le t
  have l := log_nonneg t
  have p := radialPos tp
  have w := mul_nonneg he.le l
  have r := mul_nonneg (mul_nonneg p.le hd.le) (abs_nonneg (k-ρ*T))
  rcases le_total (ρ*T/2) k with h|h
  · have hi : T ≤ 2/ρ*(k+1) := by
      field_simp
      linarith
    have g := log_le_log tp hi
    rw [log_mul (by positivity) (by positivity)] at g
    linarith only [g,v,w,r]
  have vv : radial T*log T ≤ d*ρ/2 := le_of_lt u
  have j := mul_le_mul_of_nonneg_left vv (mul_pos tp p).le
  have i := mul_le_mul_of_nonneg_left
    (show ρ*T/2 ≤ |k-ρ*T| from le_trans (by linarith : ρ*T/2 ≤ -(k-ρ*T)) (neg_le_abs _))
    (mul_pos p hd).le
  linarith only [j,i,congrArg (fun x => x * log T) (radialSquare tp),l,w,
    log_nonneg (show 1 ≤ k+1 by linarith)]

theorem leadingPositive {v : ℝ} (h : RootRate v) : 0 < leadingCost v := by
  have i := h.pos
  have t : 0 < log 3 := log_pos (by norm_num)
  have e : 1 < v*log 3 := (div_lt_iff₀ t).mp h.range.1
  have r := log_le_sub_one_of_pos (inv_pos.mpr i)
  rw [log_inv] at r
  have k : -log v*v ≤ 1-v := by
    simpa [sub_mul,i.ne'] using mul_le_mul_of_nonneg_right r i.le
  have a : 0 < 1-v := sub_pos.mpr h.range.2
  rw [leadingCost,← neg_lt_iff_pos_add,←neg_div,div_lt_iff₀ t]
  apply lt_of_mul_lt_mul_right _ i.le
  linarith only [k,mul_lt_mul_of_pos_left e a]

end
end TripleBend
#print axioms TripleBend.shiftLog
#print axioms TripleBend.leadingPositive
