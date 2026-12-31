import BendTightWalk
namespace TripleBend
open CapHistory Tangent Real TripleCount
noncomputable section

def payLog (D B T : ℝ) (M : ℕ) :=
  log B + 14*log (log T) + 14*((M:ℝ)*reserve T) - log (entry D T M)

lemma polynomialBound {B L m : ℝ} (b : 0 < B) (l : 0 < L) (p : 0 ≤ m) :
    B*(L+m)^14 ≤ exp (log B + 14*log L + 14*(m*(1/L))) := by
  have t : 0 < L+m := by positivity
  rw [←log_le_iff_le_exp (by positivity),log_mul b.ne' (by positivity),log_pow]
  have z := log_le_sub_one_of_pos (div_pos t l)
  rw [log_div t.ne' l.ne',show (L+m)/L-1 = m*(1/L) by field_simp;ring] at z
  push_cast
  linarith only [z]

lemma extrasNN {w x : ℝ} (p : 0 < w) (q : 0 ≤ x) (B : ℝ) : 0 ≤ extras w B x := by
  have c : 0 ≤ log (1+2*debit 1) := log_nonneg
    (le_add_of_nonneg_right (by unfold debit;positivity))
  unfold extras fixedFee radiusCost radBound visitFee coeff missCost lossTwo lossOne
  positivity

theorem payment {w D : ℝ} (hw : 0 < w) (hp : 0 < D) :
    ∃ B : ℝ, 0 < B ∧ ∀ T, 1 ≤ T → 1 ≤ log T → ∀ M : ℕ,
      extras w CapHistory.slack (log T + M) * (512 * log T) * exp 25 ≤ exp (payLog D B T M) := by
  obtain ⟨B,b,c⟩ := Degree.allFees w CapHistory.slack D
  refine ⟨B,b,?_⟩
  intro T t y M
  have l := zero_lt_one.trans_le y
  have k := Nat.cast_nonneg (α:=ℝ) M
  have m : 1 ≤ log T + M := by linarith
  have z := extrasNN hw (zero_le_one.trans m) CapHistory.slack
  rw [payLog,exp_sub,exp_log (entryPos hp t M),le_div_iff₀ (entryPos hp t M)]
  refine le_trans ?_ (polynomialBound b l k)
  refine le_trans ?_ ((le_abs_self _).trans (c _ m))
  have s := startPos t M
  apply mul_le_mul _ _ (entryPos hp t M).le (by positivity)
  · apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    apply mul_le_mul_of_nonneg_left _ z
    linarith
  unfold entry
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply pow_le_pow_left₀ (by linarith : 0 ≤ 1+startHeight T M)
  unfold startHeight slackWidth
  linarith

def allowanceLog (v B : ℝ) := 2 + log B + log (2/centre v)
def exponent (v B T : ℝ) := (allowanceLog v B + 14*log (log T))/log T

lemma tightTotal {v B T D : ℝ} (h : RootRate v) (t : 1 ≤ T) (l : 0 < log T)
    (s : 16*reserve T ≤ saving v/2) {N K M : ℕ} (bal : balanced N T K M) :
    logFee v (rates v K) N (bendIndex v K) T (startHeight T M) - M/8 +
      laneCost v T (reserve T) K M + walkLog v D T K M + payLog D B T M ≤
        bill v (airyCost v) (exponent v B T) T K M + 25 := by
  have a := allFees h t bal
  have u : reserve T * log T = 1 := one_div_mul_cancel l.ne'
  unfold laneCost walkLog payLog walkBill bill radial tripleCost powerTerm exponent allowanceLog
  rw [div_mul_cancel₀ _ l.ne']
  simp only [div_eq_mul_inv] at a s ⊢
  linarith only [a,u,mul_le_mul_of_nonneg_right s (Nat.cast_nonneg M)]

end
end TripleBend
#print axioms TripleBend.payment
#print axioms TripleBend.tightTotal
