import BendQuadratic
namespace TripleBend
open Real Filter TripleCount TripleEntropy AiryODE
open scoped Topology
noncomputable section

def reserve (T : ℝ) := 1/log T
theorem reserveLim : Tendsto reserve atTop (𝓝 0) := tendsto_log_atTop.const_div_atTop 1

theorem tightSlack :
    ∀ᶠ T : ℝ in atTop, ∀ M : ℕ,
      radial T*(3*M+CapHistory.slack+1+log 3+startHeight T M) ≤ reserve T*(log T+M) := by
  have a : 0 ≤ CapHistory.slack := by
    unfold CapHistory.slack CapHistory.toll;linarith [log_pos (by norm_num : (1:ℝ)<45),cpos]
  have b : 0 < 13+CapHistory.slack := by linarith
  filter_upwards [radialLog.eventually (gt_mem_nhds (one_div_pos.mpr b)),
    eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with T u t z
  have y := zero_lt_one.trans_le z
  have n : radial T*(13+CapHistory.slack) ≤ reserve T := by
    rw [reserve,le_div_iff₀ y,mul_right_comm]
    exact ((lt_div_iff₀ b).mp u).le
  intro M
  have q := Nat.cast_nonneg (α:=ℝ) M
  refine le_trans ?_ (mul_le_mul_of_nonneg_right n (show 0 ≤ log T + M by positivity))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (radialPos t).le
  unfold startHeight slackWidth
  nlinarith only [a,q,z,log_three_lt_d9,mul_nonneg a q,mul_le_mul_of_nonneg_left z a]

variable {v : ℝ}
lemma fixedLog (h : RootRate v) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℝ, 0 ≤ k →
      5/6*log T - 5/6*log (k+1) ≤ log (2/centre v) + radial T*(drift v/4)*|k-centre v*T| := by
  let ρ := centre v
  let d := drift v/4
  have hr : 0 < ρ := positiveCentre h
  have hd : 0 < d := by unfold d;have := positiveDrift h;positivity
  have a : 0 < d*ρ/2 := by positivity
  have w : 0 ≤ log (2/ρ) := log_nonneg ((le_div_iff₀ hr).mpr (by
    unfold ρ;linarith [(centreRange h.range h.eq).2.2]))
  filter_upwards [radialLog.eventually (gt_mem_nhds a),eventually_ge_atTop (1:ℝ)]
    with T u t
  intro k hk
  change _ ≤ log (2/ρ) + radial T*d*|k-ρ*T|
  have tp := zero_lt_one.trans_le t
  have l := log_nonneg t
  have p := radialPos tp
  have r := mul_nonneg (mul_nonneg p.le hd.le) (abs_nonneg (k-ρ*T))
  rcases le_total (ρ*T/2) k with h|h
  · have hi : T ≤ 2/ρ*(k+1) := by field_simp;linarith
    have g := log_le_log tp hi
    rw [log_mul (by positivity) (by positivity)] at g
    linarith only [g,w,r]
  have vv : radial T*log T ≤ d*ρ/2 := le_of_lt u
  have j := mul_le_mul_of_nonneg_left vv (mul_pos tp p).le
  have i := mul_le_mul_of_nonneg_left
    (show ρ*T/2 ≤ |k-ρ*T| from le_trans (by linarith : ρ*T/2 ≤ -(k-ρ*T)) (neg_le_abs _))
    (mul_pos p hd).le
  linarith only [j,i,congrArg (fun x => x * log T) (radialSquare tp),l,w,
    log_nonneg (show 1 ≤ k+1 by linarith)]

end
end TripleBend
#print axioms TripleBend.fixedLog
#print axioms TripleBend.tightSlack
