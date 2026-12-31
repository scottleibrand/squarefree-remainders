import BendSmall
namespace TripleBend
open Real CapHistory Tangent
noncomputable section

def soften (T : ℝ) := 1/(8*log T)
def lossOne (x : ℝ) := 1+16*x+16*(exp 1*(1+32*x)^2*x)
def lossTwo (x : ℝ) := 1+(3+2*(lossOne x*(1+2*x)))*lossOne x

lemma lossExact {T : ℝ} (h : 1 ≤ log T) :
    secondLoss (soften T) = lossTwo (log T) := by
  have p : 0 < log T := by linarith
  have e : firstLoss (soften T) = lossOne (log T) := by
    unfold firstLoss densityLoss lossOne soften
    field_simp;ring
  rw [secondLoss,pay,e,lossTwo,show 1/(4*soften T)=2*log T by unfold soften;field_simp;ring]

lemma lossMono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : lossTwo x ≤ lossTwo y := by
  have p := hx.trans h
  unfold lossTwo lossOne
  gcongr

open TripleBend.Small in
theorem lossSmall : Small lossTwo := by
  have p : Small lossOne := ((const 1).add ((const 16).mul linear)).add
    ((const 16).mul (((const (exp 1)).mul
      (((const 1).add ((const 32).mul linear)).pow 2)).mul linear))
  exact (const 1).add (((const 3).add
    ((const 2).mul (p.mul ((const 1).add ((const 2).mul linear))))).mul p)

lemma flatFactor {T : ℝ} (z : 1 ≤ log T) :
    tabFactor (8*soften T) (slackWidth T) ≤ exp 14 := by
  have p : 0 < log T := by linarith
  have e : 8*soften T = 1/log T := by unfold soften;field_simp
  rw [tabFactor,e,sq,←exp_add,exp_le_exp]
  unfold slackWidth
  field_simp;linarith

def radBound (w x : ℝ) := w + log (1+2*debit 1) + x

lemma allowanceBound {T : ℝ} {N : ℕ} (t : 1 ≤ T) (mid : Middle T N) (M : ℕ) (w : ℝ) :
    w+allowance N M ≤ radBound w (log T+M) := by
  have u : 0 < debit 1 := exp_pos _
  have a : 1+N*debit 1 ≤ (1+2*debit 1)*T := by
    have r : N ≤ 2*T := by linarith [mid.right]
    linarith only [mul_le_mul_of_nonneg_right r u.le,t]
  have z := log_le_log (by positivity) a
  rw [log_mul (by positivity) (by linarith : T ≠ 0)] at z
  unfold allowance radBound
  linarith [Nat.cast_nonneg (α:=ℝ) M]

end
end TripleBend
#print axioms TripleBend.lossSmall
