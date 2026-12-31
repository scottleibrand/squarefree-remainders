import BendEnvelope
namespace TripleBend
open CapHistory TripleCount Real Filter
noncomputable section

def walkBill (v C ε T : ℝ) (K M : ℕ) :=
  -C*T^((1:ℝ)/3) - 5/6*log T + ε*(log T+M) + radial T * (drift v * distance v T K) / 2

def bill (v C ε T : ℝ) (K M : ℕ) :=
  -tripleCost (leadingCost v) C (powerTerm v) T + ε*log T -
    (drift v/2/√T)*distance v T K - (saving v/2)*M

def walkGoal (v C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ K M : ℕ, (K:ℝ) ≤ T →
    walk (rates v K) (radial T) (bendIndex v K) 0 (startHeight T M) ≤
      exp (walkBill v C ε T K M)

lemma slotBill {v T : ℝ} (h : RootRate v) (t : 0 < T) (C ε : ℝ) (K M : ℕ) :
    slotTarget (leadingCost v) C (powerTerm v) ε T (drift v/2) (saving v/2)
      (drift v/2/√T*(centre v*T)) K M = exp (bill v C ε T K M)/√T := by
  rw [slotTarget,←mul_sub,abs_mul,abs_of_pos (by have := positiveDrift h;positivity :
    0 < drift v/2/√T),div_mul_eq_mul_div,←exp_add,←exp_add]
  unfold bill distance
  congr 2;ring

lemma billTotal {T v ε b : ℝ} (h : RootRate v) (t : 1 ≤ T) (be : 3*b ≤ ε)
    (bs : 3*b ≤ saving v/2) (C : ℝ) {N K M : ℕ} (bal : balanced N T K M) :
    logFee v (rates v K) N (bendIndex v K) T (startHeight T M) - M/8 +
      laneCost v T b K M + walkBill v C b T K M + b*(log T+M) ≤
        bill v C ε T K M + 25 := by
  have a := allFees h t bal
  unfold laneCost walkBill bill radial tripleCost powerTerm
  simp only [div_eq_mul_inv] at a bs ⊢
  linarith only [a,mul_le_mul_of_nonneg_right bs (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_right be (log_nonneg t)]

/-- The constant, polynomial and gamma factors consume only a
vanishing fraction of the budget. -/
theorem overheadPaid {w b : ℝ} (hw : 0 < w) (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop, ∀ M : ℕ, extras w CapHistory.slack (log T+M) *
        (512*log T)*exp 25 ≤ exp (b*(log T+M)) := by
  let u := extras w CapHistory.slack
  have z := ((extrasSmall w CapHistory.slack).mul
    ((Small.const 512).mul Small.linear)).mul (Small.const (exp 25))
  filter_upwards [z.pay hb,tendsto_log_atTop.eventually (eventually_ge_atTop 0)] with T h p
  intro M
  rw [mul_add b]
  refine le_trans ?_ (h M)
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply mul_le_mul_of_nonneg_left
  · linarith [Nat.cast_nonneg (α:=ℝ) M]
  have e := Nat.cast_nonneg (α:=ℝ) M
  have c : 0 ≤ log (1+2*debit 1) := log_nonneg
    (le_add_of_nonneg_right (by unfold debit;positivity))
  unfold extras fixedFee radiusCost radBound visitFee coeff missCost lossTwo lossOne
  positivity

end
end TripleBend
#print axioms TripleBend.billTotal
