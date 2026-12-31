import BendOverhead
namespace TripleBend
open Real Filter CapHistory
open scoped Topology
noncomputable section

def radial (T : ℝ) := 1/√T
lemma radialLim : Tendsto radial atTop (𝓝 0) := tendsto_sqrt_atTop.const_div_atTop 1

lemma radialLog : Tendsto (fun T => radial T*log T) atTop (𝓝 0) := by
  have a := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  simpa [radial,sqrt_eq_rpow,div_eq_mul_inv,mul_comm] using a

lemma radialPos {T : ℝ} (t : 0 < T) : 0 < radial T := by unfold radial;positivity

lemma radialSquare {T : ℝ} (t : 0 < T) : T * (radial T)^2 = 1 := by
  rw [radial,div_pow,sq_sqrt t.le,one_pow,mul_div_cancel₀ _ t.ne']

lemma ready {v : ℝ} (h : RootRate v) :
    ∀ᶠ T : ℝ in atTop, Fit v (radial T) (soften T) := by
  have p : Tendsto soften atTop (𝓝 0) :=
    (tendsto_log_atTop.const_mul_atTop (by norm_num : (0:ℝ)<8)).const_div_atTop 1
  have a := ceiling h.pos h.eq
  have c := h.pos
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    radialLim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    radialLog.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16)),
    p.eventually (gt_mem_nhds (by linarith : 0 < (9867/10000-v)/16)),
    p.eventually (gt_mem_nhds (by linarith : 0 < v/8))] with T t z sd sl ep wp
  change radial T*log T < 1/16 at sl
  exact ⟨by linarith [(TripleEntropy.bracket h.pos h.eq).1],by linarith,
    by unfold soften;positivity,(radialPos t).le,sd.le,
    by unfold soften;field_simp;linarith,by linarith⟩

lemma slackSmall {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ M : ℕ,
      radial T*(3*M+slack+1+log 3+startHeight T M) ≤ ε*(log T+M) := by
  have p : 0 < 13+slack := by
    unfold slack toll
    linarith [log_pos (by norm_num : (1:ℝ)<45),TripleEntropy.cpos]
  filter_upwards [radialLim.eventually (gt_mem_nhds (div_pos e p)),
    eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T q t z
  have a : 0 ≤ slack := by
    unfold slack toll;linarith [log_pos (by norm_num : (1:ℝ)<45),TripleEntropy.cpos]
  intro M
  have b := Nat.cast_nonneg (α:=ℝ) M
  apply le_trans _ (mul_le_mul_of_nonneg_right ((lt_div_iff₀ p).mp q).le
    (show 0 ≤ log T+M by linarith))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (radialPos t).le
  unfold startHeight slackWidth
  nlinarith [log_three_lt_d9]

end
end TripleBend
#print axioms TripleBend.ready
#print axioms TripleBend.slackSmall
