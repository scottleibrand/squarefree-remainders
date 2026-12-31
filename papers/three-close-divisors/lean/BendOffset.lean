import BendFee
namespace TripleBend
open Real TripleCount TripleEntropy CapHistory
noncomputable section
variable {v T : ℝ}

lemma areaLower (h : RootRate v) :
    TripleEntropy.join v ≤ v*areaToJoin v := by
  have j : 0 ≤ TripleEntropy.join v := by linarith [h.cut.1]
  have b := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) j
    (intervalIntegrable_const (c:=1/v)) (bendCont.intervalIntegrable _ _)
    (fun _ hx => belowBend h.range h.eq hx.2)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one_div] at b
  rw [mul_comm]
  exact (div_le_iff₀ h.pos).mp b

lemma positiveDrift (h : RootRate v) : 0 < drift v :=
  add_pos_of_nonneg_of_pos (sub_nonneg.mpr (areaLower h)) (div_pos cpos gp0)

lemma positiveCentre (h : RootRate v) : 0 < centre v :=
  div_pos (sub_pos.mpr h.range.1) (positiveDrift h)

lemma offsetMean (h : RootRate v) (K : ℕ) :
    |level (rates v K) 0 (bendIndex v K) - K*areaToJoin v| ≤ log 3 := by
  by_cases z : 0 < K
  · have e := areaError h.range z
    have k := compareMeans v z (le_refl (bendIndex v K))
    rw [abs_le]
    constructor <;> linarith [e.1,e.2,k.1,k.2]
  rw [Nat.eq_zero_of_not_pos z]
  simpa [bendZero] using gp0.le

lemma offsetRound (v : ℝ) (h : RootRate v) (K : ℕ) :
    0 ≤ TripleEntropy.join v*K - bendIndex v K ∧
    TripleEntropy.join v*K - bendIndex v K ≤ 1 := by
  rw [←cutExact]
  have z : 0 ≤ TripleEntropy.join v := by linarith [h.cut.1]
  exact ⟨sub_nonneg.mpr (horizonUpper z _), by unfold horizon;linarith [Nat.lt_floor_add_one (TripleEntropy.join v*K)]⟩

def distance (v T : ℝ) (K : ℕ) := |(K:ℝ)-centre v*T|
def uncapped (v T : ℝ) (N K M : ℕ) :=
  level (rates v K) (startHeight T M) (bendIndex v K) + (↑(N-bendIndex v K):ℝ)/v - T

lemma budgetError {N K M : ℕ} (b : balanced N T K M) :
    |(N:ℝ) - (T+log (3/2)*K)/log 3| ≤ 3*M+CapHistory.slack := by
  have g := gp
  have p := gp0
  have y := cpos
  have r : 0 ≤ CapHistory.slack := by
    unfold CapHistory.slack toll
    linarith [log_pos (show (1:ℝ)<45 by norm_num)]
  have w : 0 ≤ 3*(M:ℝ) + CapHistory.slack := by positivity
  have e := mul_le_mul_of_nonneg_right g.le w
  have k := b.1
  have a := b.2
  unfold toll at k a
  rw [abs_le]
  constructor
  · rw [le_sub_comm,div_le_iff₀ p];linarith
  rw [sub_le_comm,le_div_iff₀ p];linarith

end
end TripleBend
#print axioms TripleBend.offsetMean
