import TripleCapSum
namespace TripleEntropy
open Real
noncomputable section

lemma expNegQuad {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1-x+x^2 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos x)]
  have h : 0 ≤ 1-x+x^2 := by nlinarith [sq_nonneg (x-1/2)]
  nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp x) h,pow_nonneg hx 3]

/-- Shift the fractional tilt *once* by an amount proportional to the distance
from the join. The bound is valid beyond the curved part of the profile. -/
theorem movedSlope {p x : ℝ} (p0 : 0 < p) (p1 : p < 1) (hx : 0 ≤ x) :
    slope (penalty p + x/log (3/2)) ≤ slope (penalty p) + p*(-x+x^2) := by
  have a := sub_pos.mpr p1
  have b : -(log (3/2)) * (penalty p + x/log (3/2)) =
      -(log (2*(1-p)/p)) + -x := by
    rw [neg_mul,mul_add,mul_div_cancel₀ _ cpos.ne',penalty,
      mul_div_cancel₀ _ cpos.ne',neg_add]
  rw [exact_slope p0 p1,slope,b,exp_add,exp_neg,exp_log (by positivity)]
  have e : 1 + 2*((2*(1-p)/p)⁻¹ * exp (-x)) = (1-p+p*exp (-x))/(1-p) := by
    field_simp
  have m : 0 < 1-p+p*exp (-x) := by positivity
  rw [e,log_div m.ne' a.ne']
  linarith [log_le_sub_one_of_pos m,mul_le_mul_of_nonneg_left (expNegQuad hx) p0.le]

def tangent (p : ℝ) (n k : ℕ) :=
  n*slope (penalty p) + penalty p * log (3/2)*k

lemma shiftedCap {p x : ℝ} (p0 : 0 < p) (p1 : p < 1) (hx : 0 ≤ x)
    (allowed : penalty p + x/log (3/2) ∈ Set.Icc (0:ℝ) 1) (n k : ℕ) :
    capped n k ≤ exp (tangent p n k + (k-n*p)*x + n*p*x^2) := by
  refine (tilt n k allowed).trans (exp_le_exp.mpr ?_)
  rw [add_mul (penalty p),div_mul_cancel₀ _ cpos.ne']
  unfold tangent
  linarith only [mul_le_mul_of_nonneg_left (movedSlope p0 p1 hx) (Nat.cast_nonneg n)]

/-- J is the last index before k/p. Here Q = H^3. -/
theorem parabola {p η Q : ℝ} (p0 : 0 < p) (p1 : p < 1)
    (e : 0 < η) (q : 0 < Q) {J j k : ℕ}
    (rounded : (k:ℝ) ≤ J*p+1) (h0 : 0 ≤ penalty p)
    (room : η*(J+j:ℕ) ≤ Q*((1-penalty p)*log (3/2)))
    (small : η*(J+j:ℕ) ≤ Q/2) :
    capped (J+j) k ≤ exp (tangent p (J+j) k + 1 - (p*η/2)*j^2/Q) := by
  let x := η*j/Q
  have nx : 0 ≤ x := by unfold x;positivity
  have bound : x ≤ 1/2 := by
    unfold x
    apply (div_le_iff₀ q).mpr
    push_cast at small
    nlinarith
  have allowed : penalty p + x/log (3/2) ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨add_nonneg h0 (div_nonneg nx cpos.le),?_⟩
    rw [←le_sub_iff_add_le',div_le_iff₀ cpos]
    unfold x
    apply (div_le_iff₀ q).mpr
    push_cast at room
    nlinarith
  refine (shiftedCap p0 p1 nx allowed (J+j) k).trans (exp_le_exp.mpr ?_)
  have main : ((J+j:ℕ):ℝ)*x ≤ j/2 := by
    unfold x
    rw [←mul_div_assoc,div_le_iff₀ q]
    linarith only [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) j)]
  have id : (p*η/2)*j^2/Q = p*j*x/2 := by unfold x;ring
  rw [id]
  have z := mul_le_mul_of_nonneg_right main (mul_nonneg p0.le nx)
  push_cast at z ⊢
  linarith only [z,bound,mul_le_mul_of_nonneg_right rounded nx]

end
end TripleEntropy
#print axioms TripleEntropy.parabola
