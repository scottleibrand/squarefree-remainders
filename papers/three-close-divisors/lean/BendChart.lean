import BendRiemann
namespace TripleBend
open Real TripleCount TripleEntropy CapHistory
noncomputable section

def slackWidth (T : ℝ) := log T/2+6
def startHeight (T : ℝ) (M : ℕ) := (M:ℝ)+1+slackWidth T

lemma widthPos {T : ℝ} (ht : 1 ≤ T) : 0 ≤ slackWidth T := by
  unfold slackWidth; linarith [log_nonneg ht]

lemma startPos {T : ℝ} (ht : 1 ≤ T) (M : ℕ) : 0 ≤ startHeight T M := by
  unfold startHeight
  have h := widthPos ht
  positivity

variable {v s η T : ℝ}

lemma lowAt (h : RootRate v) (t : 1 ≤ T) {i K : ℕ}
    (hk : (K:ℝ) ≤ T) (hi : i < bendIndex v K) :
    log (CapHistory.count (i+1) K) ≤ level (rates v K) 0 (i+1) ∧
    level (rates v K) 0 (i+1) ≤ log (CapHistory.count (i+1) K)+slackWidth T := by
  have k : 0 < K := Nat.pos_of_ne_zero fun e => by simp [e,bendZero] at hi
  have e : (i+1:ℕ) ≤ horizon h.slope.s K := by
    change _ ≤ horizon (TripleEntropy.join v) K
    rw [cutExact];exact hi
  have r := (Nat.cast_le.mpr e : ((i+1:ℕ):ℝ) ≤ _).trans
    ((horizonUpper h.slope.lo K).trans (mul_le_mul_of_nonneg_right h.slope.hi (Nat.cast_nonneg _)))
  have c := countProfile k (Nat.succ_pos i) r
  have u := compareMeans v k (show i+1 ≤ bendIndex v K from hi)
  refine ⟨c.1.trans u.1,?_⟩
  have fr : ((i+1:ℕ):ℝ) ≤ 2*T := by linarith
  have a := log_le_log (by positivity) fr
  rw [log_mul (by norm_num) (by linarith : T ≠ 0)] at a
  unfold slackWidth
  linarith [u.2,c.2,log_three_lt_d9,log_two_lt_d9]

theorem chart (h : RootRate v) (f : Fit v s η) (t : 1 ≤ T) {K : ℕ} (hk : (K:ℝ) ≤ T)
    (M : ℕ) :
    Chart v η (bendIndex v K) K M (startHeight T M) (slackWidth T) (rates v K) := by
  refine ⟨startPos t M,widthPos t,le_trans ?_ (rateLow h K 0),rateInc h K,rateCap h K,
    rateLast v K,?_,?_⟩
  · have k : 1/2 ≤ 1/log 3 := one_div_le_one_div_of_le gp0 (by linarith [log_three_lt_d9])
    linarith [f.v1,f.weak]
  · intro i hi
    have u := (lowAt h t hk hi).2
    rw [wall,level,startHeight]
    rw [level] at u
    linarith
  intro i hi
  have u := (lowAt h t hk hi).1
  rw [wall,level,startHeight]
  rw [level] at u
  linarith

end
end TripleBend
#print axioms TripleBend.chart
