import TripleEarly
import TripleBend
namespace TripleCount
open Real Finset TripleEntropy
noncomputable section

/-- Three ways to certify the height at one index. In the interior,
a fixed error allows log(i)/2 in place of log(T)/2 on macroscopic indices. -/
def wallAt (δ W : ℝ) (K i : ℕ) (b : ℝ) : Prop :=
  (i:ℝ)*log 3 ≤ b+W ∨
  ((3/2:ℝ)*K ≤ i ∧ (i:ℝ) ≤ 1.59*K ∧
    (i:ℝ)*entropy ((K:ℝ)/i) ≤ b+W) ∨
  ((3/2+δ)*K ≤ (i:ℝ) ∧ (i:ℝ) ≤ 1.59*K ∧
    (i:ℝ)*entropy ((K:ℝ)/i) ≤ b+W+log i/2)

def wallFactor (δ W : ℝ) := (1+8*exp 2/δ)*exp W

lemma wallCap {δ W b : ℝ} {i K : ℕ} (h : wallAt δ W K i b)
    (hd : 0 < δ) (ds : δ ≤ 1/10) (hk : 0 < K) :
    capped i K ≤ wallFactor δ W * exp b := by
  have pos : (0:ℝ) < K := by positivity
  have t : exp (b+W) ≤ wallFactor δ W * exp b := by
    rw [exp_add,wallFactor]
    linarith only [show 0 ≤ 8*exp 2/δ * exp W * exp b by positivity]
  rcases h with h|⟨l,u,h⟩|⟨l,u,h⟩
  · refine le_trans ?_ ((exp_le_exp.mpr h).trans t)
    have z := tilt i K (h:=0) (by simp)
    norm_num [TripleEntropy.slope] at z
    exact z
  · have pi : (0:ℝ) < i := by linarith
    have lo : 4/7 ≤ (K:ℝ)/i := (le_div_iff₀ pi).mpr (by linarith)
    have hi : (K:ℝ)/i ≤ 2/3 := (div_le_iff₀ pi).mpr (by linarith)
    exact (curvedBound i K lo hi (mul_div_cancel₀ _ pi.ne').symm).trans
      ((exp_le_exp.mpr h).trans t)
  · have pi : (0:ℝ) < i := by nlinarith
    have sq : exp (log i/2) = √(i:ℝ) := by
      rw [sqrt_eq_rpow,rpow_def_of_pos pi];congr 1;ring
    have e := exp_le_exp.mpr h
    rw [exp_add,sq] at e
    have f := (interior hk hd ds l u).trans (mul_le_mul_of_nonneg_left e (by positivity))
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr pi)
    apply le_of_mul_le_mul_left _ hd
    rw [←mul_assoc δ (capped _ _)]
    refine f.trans ?_
    rw [wallFactor,exp_add]
    field_simp
    linarith only [hd]

def meanSum (d : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range i, d j
def visits {r : ℕ} (d : ℕ → ℝ) (x : Times r) :=
  ∑ i ∈ range r, exp (-walk d x (i+1))

theorem wallVisits {δ W : ℝ} {r K : ℕ} (hd : 0 < δ) (ds : δ ≤ 1/10) (hk : 0 < K)
    {d : ℕ → ℝ} (wall : ∀ i < r, wallAt δ W K (i+1) (meanSum d (i+1)))
    (x : Times r) :
    clockSum x (overlapTerm K) ≤ wallFactor δ W * visits d x := by
  unfold clockSum visits
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  refine (mul_le_mul_of_nonneg_right (wallCap (wall i (mem_range.mp hi)) hd ds hk)
    (exp_pos (-partialTime x (i+1))).le).trans_eq ?_
  rw [mul_assoc,←exp_add,walk,sum_sub_distrib,partialTime,meanSum,neg_sub,sub_eq_add_neg]

end
end TripleCount
#print axioms TripleCount.wallVisits
