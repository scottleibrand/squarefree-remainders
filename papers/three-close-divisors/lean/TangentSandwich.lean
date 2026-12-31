import TangentTally
namespace CapHistory
open Real MeasureTheory PowerGate AiryClock PDF Tangent Finset
noncomputable section

variable {v δ : ℝ} {D : Two v δ} {b : Wall} {L : ℝ}

/-- Compare an exact discrete wall to a smooth supporting wall. -/
structure Sandwich (D : Two v δ) (b : Wall) (L : ℝ) : Prop where
  nn : 0 ≤ L
  lower : ∀ r, r < D.J → b r ≤ D.wall (r+1)
  upper : ∀ r, r < D.J → D.wall (r+1) ≤ b r + L

lemma markCap (z : Sandwich D b L) (y : ℝ) (r : ℕ) (hr : r < D.J) :
    extra D (r+1) y ≤ exp (δ*L) * stamp b δ r y := by
  unfold extra stamp Tangent.weight
  rw [← exp_add]
  apply exp_le_exp.mpr
  have k : max 0 (y-b r) ≤ |y-D.wall (r+1)| + L :=
    max_le (add_nonneg (abs_nonneg _) z.nn) (by linarith [z.upper r hr,le_abs_self (y-D.wall (r+1))])
  linarith only [mul_le_mul_of_nonneg_left k D.hd]

lemma clippedCap (z : Sandwich D b L) (le : δ ≤ 1) (y : ℝ) (r : ℕ) (hr : r < D.J) :
    min 1 (exp (D.wall (r+1)-y)) ≤ exp (δ*L) * stamp b δ r y := by
  by_cases s : D.wall (r+1) ≤ y
  · apply (min_le_right _ _).trans
    apply le_trans _ (markCap z y r hr)
    unfold extra
    rw [abs_of_nonneg (sub_nonneg.mpr s)]
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right le (sub_nonneg.mpr s)]
  apply (min_le_left _ _).trans
  unfold stamp Tangent.weight
  rw [←exp_add]
  apply one_le_exp_iff.mpr
  have k : max 0 (y-b r) ≤ L := max_le z.nn (by linarith [z.upper r hr])
  linarith only [mul_le_mul_of_nonneg_left k D.hd]

lemma marksCap (z : Sandwich D b L) (u : Hist) :
    marksCost D u ≤ exp (δ*L) * tally b δ D.N D.J u := by
  rw [marksCost,tally,mul_sum,← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum fun r _ => markCap z _ r.val r.isLt

lemma clippedSum (k : ℕ) (m : ℝ) (j : ℕ) (u : Hist) :
    clipped k m j u = ∑ i ∈ range j, min 1 (exp (log (count (i+1) k)-m-1-u (j-1-i))) := by
  induction j generalizing u with
  | zero => simp [clipped]
  | succ j ih =>
    rw [clipped,ih,sum_range_succ]
    simp only [Nat.add_sub_cancel,Nat.sub_self]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have q := mem_range.mp hi
    rw [dropH,show j-1-i+1=j-i by omega]

lemma visitsCap (z : Sandwich D b L) (le : δ ≤ 1) {m : ℝ} {k : ℕ}
    (wall : exactWall D k m) (u : Hist) :
    visits D k m u ≤ exp (δ*L) * tally b δ D.N D.J u := by
  rw [visits,clippedSum,tally,mul_sum]
  refine sum_le_sum fun r hr => ?_
  have i := mem_range.mp hr
  have h := D.early
  rw [←wall r i,dropH,show D.J-1-r+(D.N-D.J)=D.N-1-r by omega]
  exact clippedCap z le _ _ i

end
end CapHistory
#print axioms CapHistory.visitsCap
#print axioms CapHistory.marksCap
