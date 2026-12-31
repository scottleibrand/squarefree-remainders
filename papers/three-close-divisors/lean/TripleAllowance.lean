import TripleTotals
namespace TripleCount
open Real Filter
noncomputable section

/-- Any fixed linear bound on the number of steps leaves room for three
normalized costs as large as (log T)^2 each. -/
theorem allowance (B w : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, (n:ℝ) ≤ B*T N → Allowance N n w ((L N)^2) := by
  filter_upwards [lLimit.eventually (eventually_ge_atTop 12),
    lLimit.eventually (eventually_ge_atTop (4*(4*w+2))),
    tLimit.eventually (eventually_ge_atTop (8*B^2)),tLimit.eventually (eventually_ge_atTop B),
    tLimit.eventually (eventually_gt_atTop 0),logLimit.eventually (eventually_gt_atTop 0)]
    with N large wide big enough pt pn
  intro n hn
  have pl : 0 < L N := by linarith
  have one : 1 ≤ L N := by linarith
  have p4 : L N ≤ L N^4 := le_self_pow₀ one (by decide)
  have p8 : L N^4 ≤ L N^8 := pow_le_pow_right₀ one (by decide)
  have sp : 0 ≤ start N := mul_nonneg (by norm_num) (log_nonneg one)
  have sh : stride (L N) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have t : exp (L N) = T N := exp_log pt
  have a : exp (start N) = L N^10 := by
    rw [start,show 10*log (L N) = (10:ℕ)*log (L N) by norm_num,exp_nat_mul,exp_log pl]
  have z : exp (-(start N))*(L N)^2 = 1/(L N)^8 := by rw [exp_neg,a];field_simp
  have y : exp (start N + duration N) = log N * exp (-(start N)) := by
    rw [show start N + duration N = T N + -(start N) by unfold duration;ring,exp_add,
      show exp (T N) = log N from exp_log pn]
  have h3 : stride (L N) = 1/(T N)^3 := by
    rw [stride,show -3*L N = -((3:ℕ)*L N) by norm_num,exp_neg,exp_nat_mul,t,one_div]
  constructor
  · exact sp
  · rw [t,sq]
    exact hn.trans (mul_le_mul_of_nonneg_right enough pt.le)
  · rw [y,mul_assoc,z,←div_eq_mul_one_div]
    gcongr
    linarith
  · rw [mul_assoc,z,←div_eq_mul_one_div,div_le_iff₀ (by positivity)]
    nlinarith only [large,p4,sh,show (L N^4)^2=L N^8 by ring]
  · rw [mul_assoc (4*w+_),z,←div_eq_mul_one_div]
    have cost : (4*w+2*stride (L N))/L N^8 ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have cell : (n:ℝ)^2*(2*stride (L N)) ≤ 1/4 := by
      rw [h3,mul_one_div,←mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2,
        mul_le_mul_of_nonneg_right big (sq_nonneg (T N))]
    linarith
end
end TripleCount
#print axioms TripleCount.allowance
