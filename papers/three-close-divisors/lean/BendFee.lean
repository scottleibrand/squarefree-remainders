import BendMesh
namespace TripleBend
open Real TripleCount TripleEntropy CapHistory
noncomputable section

def saving (v : ℝ) := 1/8 - ((v-1/log 3)+3*(-log v/log 3))
def powerTerm (v : ℝ) := 5/6-(v-1/log 3)/2

variable {v T : ℝ}

lemma savePos (h : RootRate v) : 0 < saving v := sub_pos.mpr (TripleEntropy.slack h.pos h.eq).1

lemma powerPos (h : RootRate v) : 0 < powerTerm v := by
  unfold powerTerm
  linarith [one_div_pos.mpr gp0,h.range.2]

theorem leadingUpper (h : RootRate v) {N K M : ℕ} (b : balanced N T K M) :
    -(1-v)*T - N*log v - K*profile v ≤
      -leadingCost v*T + 3*(-log v/log 3)*M := by
  have pr : profile v = -(log (3/2)*log v/log 3) := by
    have eq := h.eq
    rw [profile_eq h.pos h.eq]
    unfold equation at eq
    linarith
  have k : 0 ≤ -log v/log 3 := div_nonneg
    (neg_nonneg.mpr (log_nonpos h.pos.le h.range.2.le)) gp0.le
  have e := mul_le_mul_of_nonneg_left b.1 k
  have m : -log v/log 3*(N*log 3) = -(N*log v) := by
    have := gp0;field_simp
  rw [mul_sub,m] at e
  rw [pr,leadingCost]
  unfold toll at e
  simp only [div_eq_mul_inv] at e ⊢
  linarith only [e]

theorem allFees (h : RootRate v) (t : 1 ≤ T) {N K M : ℕ} (b : balanced N T K M) :
    logFee v (rates v K) N (bendIndex v K) T (startHeight T M) - M/8 ≤
      -leadingCost v*T - saving v*M + (v-1/log 3)/2*log T + 9 := by
  have l := mul_le_mul_of_nonneg_right
    (sub_le_sub_left (rateLow h K 0) v) (startPos t M)
  have k := leadingUpper h b
  have e := (one_div_pos.mpr gp0).le
  unfold startHeight slackWidth at l
  unfold logFee startHeight slackWidth saving
  linarith only [l,k,costLower h K,e,h.range.2]

end
end TripleBend
#print axioms TripleBend.allFees
