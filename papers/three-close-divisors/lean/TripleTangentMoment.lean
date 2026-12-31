import TripleVisitTransfer
import TangentFirst
namespace TripleCount.Occupation
open Real MeasureTheory Set Tangent
noncomputable section
variable {v η : ℝ} {V : ℝ → ℝ} {b : Wall}

/-- The past density with a mark at the current slot, clipped below the
wall only to keep the global envelope. -/
def current (b : Wall) (i : ℕ) (y : ℝ) :=
  past b (b 0) i y * exp (-max 0 (y-b i))

def weightedPast (b : Wall) : ℕ → ℝ → ℝ
  | 0 => current b 0
  | i+1 => fun y => before (b i) (weightedPast b i) y + current b (i+1) y

lemma currentEnv {r : ℝ} (hr : 0 < r) (b : Wall) (i : ℕ) : Envelope r (current b i) := by
  have h := pastEnv b (b 0) hr i
  refine h.lower (h.meas.mul (by fun_prop)) (fun x => mul_nonneg (h.nn x) (exp_pos _).le)
    fun x => ?_
  exact mul_le_of_le_one_right (h.nn x) (exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _)))

lemma weightedEnv {r : ℝ} (hr : 0 < r) (b : Wall) (i : ℕ) :
    Envelope r (weightedPast b i) := by
  induction i with
  | zero => exact currentEnv hr _ _
  | succ i ih => exact (ih.left hr _).add (currentEnv hr _ _)

lemma currentCost (b : Wall) (V : ℝ → ℝ) (n i : ℕ) :
    (∫ y in Ioi (b i), current b i y * suffix b V n i y) =
    visitAt b (b 0) V 1 n i := by
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [current,max_eq_right (sub_nonneg.mpr (le_of_lt hy)),massAt,Tangent.weight,neg_one_mul]
  ring

lemma collected (h : EndLaw v η V) (b : Wall) (n i : ℕ) (hi : i ≤ n) :
    (∫ y in Ioi (b i), weightedPast b i y * suffix b V n i y) =
    ∑ j ∈ Finset.range (i+1), visitAt b (b 0) V 1 n j := by
  induction i with
  | zero => simpa only [Nat.zero_add,weightedPast,Finset.range_one,Finset.sum_singleton] using currentCost b V n 0
  | succ i ih =>
    have f := weightedEnv h.up b i
    have g := suffixEnv b h n (i+1)
    have x := ((f.left h.up (b i)).mult g).tail h.room (b (i+1))
    have y := ((currentEnv h.up b (i+1)).mult g).tail h.room (b (i+1))
    have z := ih (Nat.le_of_succ_le hi)
    rw [suffixStep b V (show i < n from hi),swap f g h.down h.room] at z
    rw [Finset.sum_range_succ,←z,←currentCost,← integral_add x y]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [weightedPast,add_mul]

lemma firstCompare (h : EndLaw v η V) (b : Wall) (n : ℕ) (p : 0 ≤ η) (s : 4*η ≤ 1) :
    (∫ y in Ioi (b n), weightedPast b n y * V y) ≤ first b (b 0) V (4*η) n := by
  have q := collected h b n n le_rfl
  rw [suffixEnd] at q
  rw [q]
  refine Finset.sum_le_sum fun i _ => ?_
  refine setIntegral_mono_on (visitInt h b (b 0) zero_le_one n i)
    (visitInt h b (b 0) (by positivity : 0 ≤ 4*η) n i) measurableSet_Ioi fun x hx => ?_
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg s) (sub_nonneg.mpr (le_of_lt hx))))
      ((massEnv h b (b 0) n i).nn x)
end
end TripleCount.Occupation
#print axioms TripleCount.Occupation.firstCompare
