import TangentSandwich
namespace CapHistory
open Real MeasureTheory PowerGate AiryClock PDF Tangent Finset
noncomputable section

variable {v δ : ℝ} {D : Two v δ} {b : Wall} {L : ℝ}

def visitFee (w : ℝ) := 1+3*coeff w+3/2*(coeff w)^2
def tabFactor (δ L : ℝ) := (exp (δ*L))^2

lemma visitPos {w : ℝ} (hw : 0 < w) : 0 ≤ visitFee w := by
  unfold visitFee coeff;positivity

lemma tabHigh (z : Sandwich D b L) (u : Hist) :
    1 ≤ tabFactor δ L * tab b δ D.N D.J 1 u ∧
    exp (δ*L) * tally b δ D.N D.J u ≤ tabFactor δ L * tab b δ D.N D.J 1 u ∧
    (exp (δ*L) * tally b δ D.N D.J u)^2 ≤ tabFactor δ L * tab b δ D.N D.J 1 u := by
  have t := (tallyPay b D.hd D.N D.J).nn u
  have e := one_le_exp_iff.mpr (mul_nonneg D.hd z.nn)
  rw [tabFactor,tab,←mul_pow]
  have k := one_le_mul_of_one_le_of_one_le e (le_add_of_nonneg_right t)
  have r := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (zero_le_one' ℝ) :
    tally b δ D.N D.J u ≤ 1 + tally b δ D.N D.J u) (exp_pos (δ*L)).le
  exact ⟨one_le_pow₀ k, r.trans (by nlinarith only [k]), pow_le_pow_left₀
    (mul_nonneg (exp_pos _).le t) r 2⟩

lemma compareVisit (z : Sandwich D b L) (hd : δ ≤ 1) {m w : ℝ} (hm : 0 ≤ m)
    (hw : 0 < w) {k : ℕ} (wall : exactWall D k m) (u : Hist) :
    visitPrice D k w m u ≤ visitFee w * (tabFactor δ L * tab b δ D.N D.J 1 u) := by
  obtain ⟨a,g,d⟩ := tabHigh z u
  have l := visitsCap z hd wall u
  have p := (visitsPay D k m).nn u
  have c : 0 ≤ coeff w := by unfold coeff;positivity
  have f := mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left p (exp_le_one_iff.mpr (neg_nonpos.mpr hm))).trans (l.trans g))
    (show 0 ≤ 3*coeff w by positivity)
  have r := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ p l 2).trans d)
    (show 0 ≤ 3/2 * (coeff w)^2 by positivity)
  unfold visitPrice visitFee
  dsimp
  linarith only [a,f,r]

def paid (D : Two v δ) (b : Wall) (L : ℝ) (u : Hist) :=
  tabFactor δ L * times D.plan D.N 0 u (tab b δ D.N D.J 1)

lemma paidNorm (z : Sandwich D b L) (u : Hist) :
    D.plan.norm D.N 0 (u 0) ≤ paid D b L u := by
  have r := timesMono D.plan D.N 0 u (Pay.const zero_le_one) ((Pay.const
    (show 0 ≤ tabFactor δ L by unfold tabFactor;positivity)).mul
    (tabPay b D.hd D.N D.J zero_le_one)) (fun q _ _ => (tabHigh z q).1)
  rwa [timesConst,mul_one,timesMul] at r

lemma paidMarks (z : Sandwich D b L) (u : Hist) :
    times D.plan D.N 0 u (marksCost D) ≤ paid D b L u := by
  have r := timesMono D.plan D.N 0 u (marksPay D) ((Pay.const
    (show 0 ≤ tabFactor δ L by unfold tabFactor;positivity)).mul
    (tabPay b D.hd D.N D.J zero_le_one))
    (fun q _ _ => (marksCap z q).trans (tabHigh z q).2.1)
  rwa [timesMul] at r

lemma paidVisit (z : Sandwich D b L) (hd : δ ≤ 1) {m w : ℝ} (hm : 0 ≤ m)
    (hw : 0 < w) {k : ℕ} (wall : exactWall D k m) (u : Hist) :
    times D.plan D.N 0 u (visitPrice D k w m) ≤ visitFee w * paid D b L u := by
  have r := timesMono D.plan D.N 0 u (visitPay D k w m hw) ((Pay.const (visitPos hw)).mul
    ((Pay.const (show 0 ≤ tabFactor δ L by unfold tabFactor;positivity)).mul
    (tabPay b D.hd D.N D.J zero_le_one)))
    (fun q _ _ => compareVisit z hd hm hw wall q)
  rwa [timesMul,timesMul] at r
end
end CapHistory
#print axioms CapHistory.paidVisit
#print axioms CapHistory.paidMarks
