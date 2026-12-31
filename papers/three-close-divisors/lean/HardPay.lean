import HardCost
namespace TripleBend.Exact
open CapHistory Tangent Real TripleCount
noncomputable section

def payLog (v D B T : ℝ) (M : ℕ) :=
  log B + 5*log (log T) + 5*((M:ℝ)*reserve T) + refundRate v*M - log (entry D T M)

lemma polynomialBound {B L m : ℝ} (b : 0 < B) (l : 0 < L) (p : 0 ≤ m) :
    B*(L+m)^5 ≤ exp (log B + 5*log L + 5*(m*(1/L))) := by
  have t : 0 < L+m := by positivity
  rw [←log_le_iff_le_exp (by positivity),log_mul b.ne' (by positivity),log_pow]
  have z := log_le_sub_one_of_pos (div_pos t l)
  rw [log_div t.ne' l.ne',show (L+m)/L-1 = m*(1/L) by field_simp;ring] at z
  push_cast
  linarith only [z]


open TripleBend.Degree in
theorem allFees (w B D v η : ℝ) : Degree 5 (fun x =>
    fixedFee w B x * fixedVisits v η * (64/η) * exp 25 * (D * (8+x)^2)) := by
  have p : Degree 1 (radBound w) := (const _).add arg
  have q : Degree 3 (fun x => radiusCost (radBound w x)) :=
    (const 30).mul ((const 1).add ((const (63/50)).mul
      (show Degree 3 (fun x => 2*radBound w x ^ 3/3) by
        simp only [div_eq_mul_inv]; exact ((const 2).mul (p.pow 3)).mul (const _))))
  have e : Degree 3 (fixedFee w B) := ((((q.mul (const _)).mul (const _)).add
    (const _)).add (const 1))
  exact (((e.mul (const _)).mul (const _)).mul (const _)).mul
    ((const D).mul (((const 8).add arg).pow 2))

theorem payment {w D v η : ℝ} (h : RootRate v) (hw : 0 < w) (hp : 0 < D) (e : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ T, 1 ≤ T → 1 ≤ log T → ∀ M : ℕ,
      factor w v η T M * (64/η) * exp 25 ≤ exp (payLog v D B T M) := by
  obtain ⟨B,b,c⟩ := allFees w CapHistory.slack D v η
  refine ⟨B,b,?_⟩
  intro T t y M
  have l := zero_lt_one.trans_le y
  have k := Nat.cast_nonneg (α:=ℝ) M
  have m : 1 ≤ log T + M := by linarith
  have z : 0 ≤ fixedFee w CapHistory.slack (log T+M) := by
    have a : 0 ≤ log (1+2*debit 1) := log_nonneg
      (le_add_of_nonneg_right (by unfold debit;positivity))
    unfold fixedFee radiusCost radBound visitFee coeff missCost
    positivity
  have rr : 0 < refundRate v := div_pos (savePos h) (by norm_num)
  have g : 0 < fixedVisits v η := mul_pos (unitPos v e)
    (add_pos (by linarith [gapNN]) (by positivity))
  rw [payLog,exp_sub,exp_log (entryPos hp t M),le_div_iff₀ (entryPos hp t M),exp_add _ (refundRate v*M)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (polynomialBound b l k) (exp_pos _).le)
  rw [factor,mul_right_comm _ (exp _) (64/η),mul_right_comm _ (exp _) (exp 25),
    mul_right_comm _ (exp _) (entry D T M)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  refine le_trans ?_ ((le_abs_self _).trans (c _ m))
  have s := startPos t M
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold entry
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply pow_le_pow_left₀ (by linarith : 0 ≤ 1+startHeight T M)
  unfold startHeight slackWidth
  linarith

def exponent (v B T : ℝ) := (allowanceLog v B + 5*log (log T))/log T

lemma tightTotal {v B T D : ℝ} (h : RootRate v) (t : 1 ≤ T) (l : 0 < log T)
    (s : 7*reserve T ≤ saving v/4) {N K M : ℕ} (bal : balanced N T K M) :
    logFee v (rates v K) N (bendIndex v K) T (startHeight T M) - M/8 +
      laneCost v T (reserve T) K M + walkLog v D T K M + payLog v D B T M ≤
        bill v (airyCost v) (exponent v B T) T K M + 25 := by
  have a := TripleBend.allFees h t bal
  have u : reserve T * log T = 1 := one_div_mul_cancel l.ne'
  unfold laneCost walkLog payLog refundRate walkBill bill radial tripleCost powerTerm exponent allowanceLog
  rw [div_mul_cancel₀ _ l.ne']
  simp only [div_eq_mul_inv] at a s ⊢
  linarith only [a,u,mul_le_mul_of_nonneg_right s (Nat.cast_nonneg M)]

end
end TripleBend.Exact
#print axioms TripleBend.Exact.payment
#print axioms TripleBend.Exact.tightTotal
