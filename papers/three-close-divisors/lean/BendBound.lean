import BendChange
import TangentResult

namespace TripleBend
open Tangent Real MeasureTheory PowerGate AiryClock CapHistory
noncomputable section
variable {v s η A L : ℝ} {l : Rates} {D : Two v (8*η)}

/-- All free slots use the same tilt amplitude. Either sign of the displacement is allowed. -/
lemma terminalBound (hv : 1/2 ≤ v) (v1 : v ≤ 1) (he : 0 < η) (g : η < v)
    (hs : 0 ≤ s) (sd : s ≤ 1/4) (hz : s ≤ η/2) (p : ∀ i, 0 < l i)
    (a : 0 ≤ A) (T : ℝ) (J Q : ℕ) (q : 0 < Q) (last : l J=v) :
    v^(Q+J) * mass (wall l A) (free v η T Q) J 0 ≤
      tiltEnvelope v η s T (level l A J) Q *
        (exp (-cost v l J + (v-l 0)*A) * walk l s J 0 A) := by
  have vv : 0 < v := by linarith
  rw [←original vv p A s J last]
  have e : mass (wall l A) (free v η T Q) J 0 ≤
      (tiltEnvelope v η s T (level l A J) Q / v^Q) *
        mass (wall l A) (tip v s (level l A J)) J 0 := by
    apply massOrder (freeLaw he.le g T Q) (tipLaw hs (by linarith) _)
    intro x u w
    apply tipBound hv v1 he g hs sd hz T q
    cases J with
    | zero => rw [u rfl,zeroLevel]; exact neg_nonpos.mpr a
    | succ n => exact w (by omega)
  apply (mul_le_mul_of_nonneg_left e (pow_nonneg vv.le (Q+J))).trans_eq
  rw [pow_add]
  field_simp

def logFee (v : ℝ) (l : Rates) (N J : ℕ) (T A : ℝ) :=
  -(1-v)*T - N*log v - cost v l J + (v-l 0)*A

def walkPrice (v : ℝ) (l : Rates) (N J : ℕ) (T A s η : ℝ) :=
  exp (logFee v l N J T A) * tiltEnvelope v η s T (level l A J) (N-J) *
    walk l s J 0 A

theorem bareWalk (hv : 1/2 ≤ v) (v1 : v ≤ 1) (he : 0 < η) (g : η < v)
    (hs : 0 ≤ s) (sd : s ≤ 1/4) (hz : s ≤ η/2) (p : ∀ i, 0 < l i)
    (a : 0 ≤ A) (last : l D.J=v) :
    bareRate D (wall l A) D.endpoint 0 ≤
      walkPrice v l D.N D.J D.endpoint A s η := by
  have e := terminalBound hv v1 he g hs sd hz p a D.endpoint D.J (D.N-D.J)
    (Nat.sub_pos_of_lt D.early) last
  rw [Nat.sub_add_cancel D.early.le] at e
  have vv := D.hv
  have r := mul_le_mul_of_nonneg_left e
    (show 0 ≤ exp (-(1-v)*D.endpoint) / v^D.N by positivity)
  rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ vv.ne')] at r
  rw [bareRate,zero_sub,neg_mul_eq_neg_mul]
  apply r.trans_eq
  rw [walkPrice, logFee,
    show -(1-v)*D.endpoint - D.N*log v - cost v l D.J + (v-l 0)*A =
      (-(1-v)*D.endpoint-D.N*log v) + (-cost v l D.J+(v-l 0)*A) by ring,
    exp_add (_ - _),exp_sub _ (D.N*log v),exp_nat_mul,exp_log vv]
  ring
end
end TripleBend
#print axioms TripleBend.terminalBound
#print axioms TripleBend.bareWalk
