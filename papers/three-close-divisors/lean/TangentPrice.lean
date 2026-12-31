import TangentCompare
namespace CapHistory
open Real MeasureTheory PowerGate AiryClock PDF Tangent Finset
noncomputable section

variable {v δ : ℝ} {D : Two v δ} {b : Wall} {L : ℝ}

def tariff (w m B δ t : ℝ) (N : ℕ) :=
  scale (w+allowance N m) B w m * visitFee w + exp δ * missCost w t m + exp (-m/8)

lemma tariffFloor {w m : ℝ} (hw : 0 < w) (hm : 0 ≤ m) (B δ t : ℝ) (N : ℕ) :
    exp (-m/8) ≤ tariff w m B δ t N := by
  exact le_add_of_nonneg_left (add_nonneg
    (mul_nonneg (scaleNN (add_nonneg hw.le (allowanceNN _ hm)) _ _ _) (visitPos hw))
    (mul_nonneg (exp_pos _).le (missCostNN hw _ _)))

lemma paidNN (D : Two v δ) (b : Wall) (L : ℝ) (u : Hist) :
    0 ≤ paid D b L u :=
  mul_nonneg (sq_nonneg _) ((timeFn D.plan D.N 0 (tabPay b D.hd D.N D.J zero_le_one)).nn u)

lemma paidMiss (base : D.j=0) (z : Sandwich D b L) {w : ℝ} (hw : 0 < w) (m : ℝ) (u : Hist) :
    (∑ j, missPrice D w m (u 0) j) ≤ exp δ * missCost w (u 0) m * paid D b L u := by
  have r := mul_le_mul_of_nonneg_left (paidMarks z u)
    (mul_nonneg (exp_pos δ).le (missCostNN hw (u 0) m))
  rw [marksId D base, mul_sum] at r
  refine le_trans (le_of_eq ?_) r
  exact sum_congr rfl fun j _ => by unfold missPrice;ring

/-- No marked kernel remains. Only the square of a sum on ordinary
time histories must now be bounded. -/
theorem paidPrice (base : D.j=0) (z : Sandwich D b L) (hd : δ ≤ 1)
    {m w : ℝ} (hm : 0 ≤ m) (hw : 0 < w) {k : ℕ} (wall : exactWall D k m)
    (T B : ℝ) (u : Hist) :
    price D T w m B k u ≤ costChange v D.N (u 0) T *
      (tariff w m B δ (u 0) D.N * paid D b L u) := by
  have p := D.hv
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ costChange v D.N (u 0) T by
    unfold costChange;positivity)
  split
  next e =>
    have a := tariffFloor hw hm B δ (u 0) D.N
    rw [show exp (-m/8)=1 by simp [e]] at a
    exact (paidNorm z u).trans (le_mul_of_one_le_left (paidNN ..) a)
  unfold tariff cellPrice
  rw [add_mul,add_mul,mul_assoc (scale ..),mul_comm (exp (-m/8)) (paid ..)]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (paidVisit z hd hm hw wall u)
      (scaleNN (add_nonneg hw.le (allowanceNN _ hm)) _ _ _))
    (paidMiss base z hw m u))
    (mul_le_mul_of_nonneg_right (paidNorm z u) (exp_pos _).le)

end
end CapHistory
#print axioms CapHistory.paidPrice
