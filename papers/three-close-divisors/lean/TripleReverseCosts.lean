import TripleTailTimes
namespace TripleCount
open Real Finset
noncomputable section

def geoCost (B a : ℝ) := exp B / (1-exp (-a))

lemma endGeom {f : ℕ → ℝ} {B a : ℝ} {k : ℕ} (pa : 0 < a)
    (bound : ∀ i < k, f i ≤ exp (B-a*((k-(i+1):ℕ):ℝ))) :
    ∑ i ∈ range k, f i ≤ geoCost B a := by
  have w : 0 < 1-exp (-a) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have u : ∑ i ∈ range k, exp (-a)^i ≤ 1/(1-exp (-a)) := by
    rw [le_div_iff₀ w,geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left u (exp_pos B).le).trans_eq
    (by unfold geoCost;ring))
  rw [mul_sum,←sum_range_reflect f k]
  refine sum_le_sum fun i hi => ?_
  have lt := mem_range.mp hi
  have z := bound (k-1-i) (by omega)
  rw [show k-(k-1-i+1) = i by omega] at z
  refine z.trans_eq ?_
  rw [←exp_nat_mul,←exp_add]
  congr 1
  ring

def sizeTerm (t : ℝ) (_ : ℕ) (u : ℝ) := exp (u-t)
def fanTerm (K i : ℕ) (u : ℝ) := exp (log 3*i-u-log (3/2)*K)

theorem reverseCosts {r k n K : ℕ} (h : r+k=n) {a b t W D : ℝ}
    (pa : 0 < a) (bg : b < log 3) (round : log 3*n ≤ t+log (3/2)*K+W)
    (x : Times r) (y : Times k)
    (endpt : y ∈ finishSet k (t-totalGap x))
    (rev : ∀ i, ∀ hi : i ≤ k, a*i-D ≤ reverseSum y hi ∧ reverseSum y hi ≤ b*i+D) :
    clockSum (join h x y) (sizeTerm t) ≤ clockSum x (sizeTerm t) + geoCost D a ∧
    clockSum (join h x y) (fanTerm K) ≤ clockSum x (fanTerm K) + geoCost (W+1+D) (log 3-b) := by
  have low : t-totalGap x-1 ≤ totalGap y := endpt.2.1
  have high : totalGap y ≤ t-totalGap x := endpt.2.2
  rw [splitClock,splitClock]
  constructor
  · apply add_le_add_right
    apply endGeom pa
    intro i hi
    unfold sizeTerm
    apply exp_le_exp.mpr
    have z := reverseTime y (i+1) hi
    linarith only [z,(rev _ (Nat.sub_le k (i+1))).1,high]
  · apply add_le_add_right
    apply endGeom (sub_pos.mpr bg)
    intro i hi
    unfold fanTerm
    apply exp_le_exp.mpr
    have z := reverseTime y (i+1) hi
    have eq : (n:ℝ) = (r+(i+1):ℕ) + ((k-(i+1):ℕ):ℝ) := by
      exact_mod_cast (show n = r+(i+1)+(k-(i+1)) by omega)
    linarith only [z,(rev _ (Nat.sub_le k (i+1))).2,low,round,congrArg (log 3 * ·) eq]
end
end TripleCount
#print axioms TripleCount.reverseCosts
