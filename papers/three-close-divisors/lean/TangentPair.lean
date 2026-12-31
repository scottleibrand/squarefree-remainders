import TangentMoments
namespace Tangent
open Real MeasureTheory Finset Set
noncomputable section

variable {v η : ℝ} {b : Wall} {V : ℝ → ℝ}

lemma heightPay {x : ℝ} (he : 0 < η) (hx : 0 ≤ x) :
    weight (8*η) x * (1+x) ≤ (1+1/(4*η))*weight (4*η) x := by
  have k : 1+x ≤ (1+1/(4*η))*exp (4*η*x) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
    field_simp
    nlinarith [mul_nonneg (sq_nonneg η) hx]
  apply (mul_le_mul_of_nonneg_left k (exp_pos _).le).trans_eq
  unfold weight
  rw [mul_left_comm,←exp_add,show -(8*η)*x+4*η*x=-(4*η)*x by ring]

def pay (η : ℝ) := firstLoss η * (1+1/(4*η))

theorem payPos (he : 0 < η) : 0 < pay η :=
  mul_pos (firstPos he) (by positivity)

theorem payAt (h : EndLaw v η V) (a : Barrier v η b) (n i : ℕ) (y : ℝ) :
    pairReward b V η n i y ≤ pay η * singleReward b V (4*η) n i y := by
  let u := slide b (i+1)
  let j := n-(i+1)
  let x := max 0 (y-b i)
  have p := firstPos a.small
  have mn := (massEnv' h u j).nn y
  have sy : max 0 (y-u 0) ≤ x :=
    max_le_max le_rfl (sub_le_sub_left (a.mono (Nat.le_succ i)) y)
  have e := (singleBound h (a.drop (i+1)) j y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl sy) p.le) mn)
  unfold pairReward
  apply (mul_le_mul_of_nonneg_left e (exp_pos _).le).trans
  have z := heightPay a.small (show 0 ≤ x from le_max_left ..)
  change weight (8*η) x * (firstLoss η * (1+x) * mass u V j y) ≤
    firstLoss η * (1+1/(4*η)) * (weight (4*η) x * mass u V j y)
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z p.le) mn using 1 <;> ring

theorem slotPair (h : EndLaw v η V) (a : Barrier v η b) (n i : ℕ) (t : ℝ) :
    slot b t (pairReward b V η n) i ≤ pay η * slot b t (singleReward b V (4*η) n) i := by
  have f := pastEnv b t h.up i
  have k : Envelope (-(v-η)) (singleReward b V (4*η) n i) :=
    stampEnv (mul_nonneg (by norm_num) h.pos) (massEnv' h _ _) b i
  unfold slot
  rw [←integral_const_mul]
  refine setIntegral_mono_on (prodInt f (pairEnv h b n i) h.room _)
    ((prodInt f k h.room _).const_mul _) measurableSet_Ioi fun y _ => ?_
  rw [mul_left_comm (pay η)]
  exact mul_le_mul_of_nonneg_left (payAt h a n i y) (f.nn _)

theorem pairBound (h : EndLaw v η V) (a : Barrier v η b) (n : ℕ) (t : ℝ) :
    pairs b V η n t ≤ pay η * single b V (4*η) n t := by
  have k (i) : Envelope (-(v-η)) (singleReward b V (4*η) n i) :=
    stampEnv (mul_nonneg (by norm_num) h.pos) (massEnv' h _ _) b i
  rw [pairs,single,scanSum h.down (pairEnv h b n),scanSum h.down k,mul_sum]
  exact sum_le_sum (fun i _ => slotPair h a n i t)

def secondLoss (η : ℝ) := 1 + (3+2*pay η)*firstLoss η

/-- A majorant for the square. The diagonal is paid once, and an
ordered pair uses a softer penalty at its later position. -/
def major (b : Wall) (V : ℝ → ℝ) (η : ℝ) (n : ℕ) (t : ℝ) :=
  mass b V n t + 3*single b V (4*η) n t + 2*pairs b V η n t

theorem majorBound (h : EndLaw v η V) (a : Barrier v η b) (n : ℕ) (t : ℝ) :
    major b V η n t ≤ secondLoss η * (1+max 0 (t-b 0)) * mass b V n t := by
  have z := (massEnv' h b n).nn t
  have f := singleBound h a n t
  have e := pairBound h a n t
  have p := payPos a.small
  have c := mul_le_mul_of_nonneg_left f (show 0 ≤ 3+2*pay η by positivity)
  unfold major secondLoss
  linarith only [e,c,mul_nonneg (le_max_left 0 (t-b 0)) z]
end
end Tangent
#print axioms Tangent.pairBound
#print axioms Tangent.majorBound
