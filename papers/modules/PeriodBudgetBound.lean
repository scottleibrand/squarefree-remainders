import PeriodBudgetStatement
import BudgetEarly
import EdgeConclusion
import ScreenConclusion
import SlopeProgression

/-! Any violation by a fixed period persists along a whole progression.
The truncated rate bounds the true rate above, so no estimate on missed
large primes is needed in this direction. -/
namespace PeriodBudget
open Filter BudgetStatement PowerStatement JointStatement ScreenStatement
open Representation (cycle model modulus limitModel common_cycle)
noncomputable section
variable {r B T : ℕ} {a b η : ℝ}

theorem limit_iff (r : ℕ) (a : ℝ) :
    periodic r a ↔ ∀ n : ℕ, Odd n → a ≤ limitModel r n := by
  constructor
  · intro floor n odd
    refine le_csInf ⟨_,0,_,common_cycle 0,rfl⟩ ?_
    rintro _ ⟨B,T,cy,rfl⟩
    exact floor B T n cy odd
  exact fun h B T n cy odd => (h n odd).trans (Representation.limit_upper cy r n)

lemma fixed (rp : 1 ≤ r) (cy : cycle B T) (ep : 0 < η) :
    ∃ N, ∀ n, Odd n → N ≤ H n → 2*r+1 ≤ H n →
      |truncated B r n - model B T r n| ≤ η := by
  obtain ⟨N,h⟩ := EdgeStatement.result.1 B T cy η ep
  refine ⟨N,fun n odd big fit => ?_⟩
  have e := h n odd big r rp (by omega)
  simpa only [EdgeStatement.prediction,ite_eq_left (by omega : 2*r ≤ H n)] using e

theorem necessary (rp : 1 ≤ r) (paid : Budget.rare (BudgetStatement.left r b)) :
    periodic r b := by
  intro B T x cy xo
  by_contra! low
  let η := (b - model B T r x)/2
  have ep : 0 < η := half_pos (sub_pos.mpr low)
  obtain ⟨N,compare⟩ := fixed rp cy ep
  have pos := Representation.modulus_pos B
  refine Slope.unsaved (D:=2*modulus B) (b:=x) (by positivity) ?_ paid
  filter_upwards [eventually_ge_atTop (2^(N+2*r+1))] with n big congr
  have height : N+2*r+1 ≤ H n := Nat.le_log_of_pow_le (by decide) big
  have parity := congr.of_dvd (dvd_mul_right 2 (modulus B))
  have odd := Nat.odd_iff.mpr (Eq.trans parity (Nat.odd_iff.mp xo))
  have fit : 2*r+1 ≤ H n := by omega
  refine ⟨odd,fit,?_⟩
  have cost := (abs_le.mp (compare n odd (by omega) fit)).2
  rw [Representation.periodic (congr.of_dvd (dvd_mul_left (modulus B) 2))] at cost
  apply (ScreenStatement.result.2.1 B r n).trans_lt
  unfold η at cost
  linarith only [cost,low]

theorem upper (rp : 1 ≤ r) (ok : floorAt r a) : periodic r a := by
  intro B T n cy odd
  by_contra! low
  obtain ⟨c,lo,hi⟩ := exists_between low
  exact lo.not_ge (necessary rp (Budget.early rp hi ok) B T n cy odd)

theorem strict_upper (rp : 1 ≤ r) (ok : criterion r a) :
    ∃ b, a < b ∧ periodic r b := by
  obtain ⟨b,lt,h⟩ := ok
  exact ⟨b,lt,upper rp h⟩

#print axioms limit_iff
#print axioms upper
#print axioms strict_upper

end
end PeriodBudget
