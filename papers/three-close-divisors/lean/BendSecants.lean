import BendFirstSlots
import TripleShapeSlope
namespace TripleBend
open Real TripleCount TripleEntropy AiryODE
noncomputable section
variable {v x y : ℝ} {K i : ℕ}

/-- Use the right endpoint for the descending slope and the left
endpoint for the increasing reciprocal. -/
theorem decline (hx : 3/2 ≤ x) (xy : x ≤ y) :
    Shape.slope y * (y-x) ≤ flatBend x - flatBend y := by
  have p : 0 < x := by linarith
  have q : 0 < y := by linarith
  have a : 0 < x-1 := by linarith
  have b : 0 < y-1 := by linarith
  rw [flatBend,flatBend,max_eq_right hx,max_eq_right (hx.trans xy),bend,bend,
    Shape.slope,Shape.stop,max_eq_right (hx.trans xy)]
  have e := log_le_sub_one_of_pos (show 0 < y/(y-1)/(x/(x-1)) by positivity)
  rw [log_div (by positivity) (by positivity),show y/(y-1)/(x/(x-1))-1 =
    -((y-x)/(x*(y-1))) by field_simp;ring] at e
  rw [one_div,inv_mul_eq_div]
  refine (div_le_div_of_nonneg_left (sub_nonneg.mpr xy) (mul_pos p b)
    (mul_le_mul_of_nonneg_right xy b.le)).trans ?_
  linarith only [e]

lemma rateRise (hx : 3/2 ≤ x) (xy : x ≤ y) :
    Shape.slope y * (y-x) / (flatBend x)^2 ≤ 1/flatBend y - 1/flatBend x := by
  have p := bendPos x
  have q := bendPos y
  have z := mul_nonneg (Shape.slopePos y).le (sub_nonneg.mpr xy)
  rw [show 1/flatBend y - 1/flatBend x = (flatBend x-flatBend y)/(flatBend x*flatBend y)
    by field_simp]
  refine le_trans ?_ (div_le_div_of_nonneg_right (decline hx xy) (mul_pos p q).le)
  rw [sq]
  exact div_le_div_of_nonneg_left z (mul_pos p q) (mul_le_mul_of_nonneg_left (flatAnti xy) p.le)

def lowerCharge (v : ℝ) (K i : ℕ) :=
  Shape.slope (node K (i+1)) / (centre v * flatBend (node K i)^2)

lemma gridEnd (h : RootRate v) (pk : 0 < K) (e : i ≤ bendIndex v K) :
    1 / flatBend (node K i) ≤ rates v K i := by
  rcases eq_or_lt_of_le e with a|a
  · subst i
    rw [rateLast]
    exact (one_div_le_one_div_of_le (one_div_pos.mpr h.pos)
      (belowBend h.range h.eq (lastNode h.pos K pk))).trans_eq (one_div_one_div v)
  exact le_of_eq (by rw [rates,ite_eq_left a])

theorem chargeBelow (h : RootRate v) (pk : 0 < K)
    (l : elbow K ≤ i) (r : i < bendIndex v K) :
    Bend.scaled (lowerCharge v K) (height v K) i ≤ Bend.rates (rates v K) i := by
  have a := rateRise ((elbowLower pk).trans (nodeMono K l)) (nodeMono K (Nat.le_succ i))
  have m := gridEnd h pk (Nat.succ_le_of_lt r)
  rw [Bend.rates]
  refine le_trans ?_ (sub_le_sub m (le_refl (rates v K i)))
  rw [show rates v K i = 1/flatBend (node K i) by rw [rates,ite_eq_left r]]
  refine le_trans (le_of_eq ?_) a
  have c := positiveCentre h
  have p : 0 < (K:ℝ) := by positivity
  have j := bendPos (node K i)
  have u : node K (i+1)-node K i = 1/(K:ℝ) := by
    rw [eq_div_iff p.ne',mul_comm]; exact nodeLen pk i
  rw [Bend.scaled,inv_pow,cubeHeight h,lowerCharge,u]
  field_simp

end
end TripleBend
#print axioms TripleBend.chargeBelow
