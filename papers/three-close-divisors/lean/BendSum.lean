import BendSlot
namespace TripleBend
open Finset Real
noncomputable section

def ramp (x : ℝ) := exp (min x 0)
lemma rampMono : Monotone ramp :=
  fun _ _ h => exp_le_exp.mpr (min_le_min_right _ h)

lemma rampDiff {a : ℝ} (ha : 0 ≤ a) (x : ℝ) (hx : x ≤ 0) :
    (1-exp (-a))*exp x = ramp x-ramp (x-a) := by
  rw [ramp,ramp,min_eq_left hx,min_eq_left (by linarith : x-a ≤ 0),
    sub_mul,one_mul,←exp_add,show -a+x=x-a by ring]

lemma gridDiff {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    (1-exp (-a))*exp (-|x|) ≤
      (ramp x-ramp (x-a)) + (ramp (-x)-ramp (-x-a)) := by
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h,neg_neg,rampDiff ha x h]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (rampMono (sub_le_self _ ha)))
  rw [abs_of_nonneg h,rampDiff ha (-x) (neg_nonpos.mpr h)]
  exact le_add_of_nonneg_left (sub_nonneg.mpr (rampMono (sub_le_self _ ha)))

def spread (a : ℝ) := 2*(1+a)/a

lemma spreadPos {a : ℝ} (h : 0 < a) : 0 < spread a := by unfold spread;positivity

lemma spreadEnough {a : ℝ} (ha : 0 < a) :
    2 ≤ (1-exp (-a))*spread a := by
  have z : exp (-a) ≤ 1/(1+a) := by
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp a])
  have u := mul_le_mul_of_nonneg_right (sub_le_sub_left z 1) (spreadPos ha).le
  refine le_trans (le_of_eq ?_) u
  unfold spread;field_simp;ring

/-- Uniform even when the center is nonintegral, negative or lies
past the end of the range. The proof telescopes at both ends. -/
theorem gridSum {a : ℝ} (ha : 0 < a) (c : ℝ) (n : ℕ) :
    (∑ i ∈ range n, exp (-|a*i-c|)) ≤ spread a := by
  let P : ℕ → ℝ := fun i => ramp (a*i-c-a)
  let Q : ℕ → ℝ := fun i => ramp (-(a*i-c))
  have d (i : ℕ) : (1-exp (-a))*exp (-|a*i-c|) ≤
      (P (i+1)-P i) - (Q (i+1)-Q i) := by
    have e := gridDiff ha.le (a*i-c)
    unfold P Q
    push_cast
    rw [show a*(i+1)-c-a=a*i-c by ring,show -(a*(i+1)-c)= -(a*i-c)-a by ring]
    linarith only [e]
  have u := sum_le_sum (s:=range n) (fun i _ => d i)
  rw [← mul_sum,sum_sub_distrib,sum_range_sub,sum_range_sub] at u
  have k : P n-P 0-(Q n-Q 0) ≤ 2 := by
    have x (y) : ramp y ≤ 1 := exp_le_one_iff.mpr (min_le_right _ _)
    have b : 0 ≤ P 0 := (exp_pos _).le
    have e : 0 ≤ Q n := (exp_pos _).le
    linarith only [b,e,show P n ≤ 1 from x _,show Q 0 ≤ 1 from x _]
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr
    (exp_lt_one_iff.mpr (neg_neg_of_pos ha)))).mp (u.trans (k.trans (spreadEnough ha)))
end
end TripleBend
#print axioms TripleBend.gridSum
