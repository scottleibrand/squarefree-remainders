import TangentDelay
namespace CapHistory
open MeasureTheory Real AiryClock Tangent PowerGate PDF
noncomputable section
variable {v η : ℝ}

lemma scoreLe {c : ℝ} {G : ℕ → Gate c} (P : Plan v G) (i : ℕ) (t : ℝ) :
    scoreAt P i t ≤ 1 := by
  unfold scoreAt
  exact (mul_le_of_le_one_right ((P.hardLaw i).pos t)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr (P.falling i))) (abs_nonneg _)))).trans
    ((P.hardLaw i).bound t)

variable (D : Two v (8*η))

lemma oneScore (he : 0 ≤ η) (i : ℕ) (last : i+1=D.N) (y : ℝ) :
    scoreAt D.plan i y ≤ pref v 0 y * free v η D.endpoint 0 y := by
  have j := D.early
  have k : ¬i<D.J := by omega
  have d := D.drop i
  rw [ite_eq_left (Or.inl last),last] at d
  simp [scoreAt,Two.plan,Two.hard,k,Two.gates,last,Two.center,pref,free,←exp_add]
  rw [show D.rate D.N-D.rate i= -(8*η) by linarith]
  linarith only [mul_nonneg he (abs_nonneg (y-D.endpoint))]

lemma flatMass (he : 0 ≤ η) (g : η < v) (n i : ℕ) (endpt : i+n=D.N)
    (nonempty : 0 < n) (u : Hist) :
    times D.plan n i u (fun _ => 1) ≤
      pref v n (u 0) * free v η D.endpoint n (u 0) := by
  induction n generalizing u i with
  | zero => omega
  | succ n ih =>
    rw [times,free]
    have r := freeLaw he g D.endpoint n
    refine orderDelay D.hv n (u 0)
      (fun s => mul_nonneg ((scorePay D.plan i).nn _) ((timeFn _ _ _ (Pay.const zero_le_one)).nn _))
      (r.env.tail r.down) ?_
    intro s
    cases n with
    | zero =>
      rw [times,mul_one]
      exact oneScore D he i endpt _
    | succ n =>
      apply (mul_le_of_le_one_left ((timeFn _ _ _ (Pay.const zero_le_one)).nn _)
        (scoreLe D.plan i _)).trans
      exact ih (i+1) (by omega) (by omega) (nextTime u s)

lemma flatTab (he : 0 ≤ η) (g : η < v) (n i : ℕ) (last : i+n=D.N)
    (nonempty : 0 < n) (u : Hist) (b : Wall) (A : ℝ) :
    times D.plan n i u (tab b (8*η) n 0 A) ≤
      pref v n (u 0) * Tangent.square b (free v η D.endpoint n) η 0 A (u 0) := by
  have e : tab b (8*η) n 0 A = (fun _ => A^2) := by ext;simp [tab,tally]
  have h := flatMass D he g n i last nonempty u
  rw [timesConst,mul_one] at h
  rw [e,timesConst,Tangent.square,mul_comm (A^2),←mul_assoc (pref v n (u 0))]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg A)

end
end CapHistory
#print axioms CapHistory.flatTab
