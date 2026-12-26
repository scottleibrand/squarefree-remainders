import FirstCurveGrid

/-! A point on the finite curve cannot exceed the harmonic mean of
the two limiting failure rates. One bound uses all remaining bins,
the other bounds every bin by the rate from the lower experiment. -/
namespace FirstCurve
open Finset Filter Representation Spread PowerStatement PrefixStatement
open ScreenStatement DyadicStatement
open NoHit (blank raw frequency)
open ZeroStatement (lateModel earlyModel loss)
open FirstCurveStatement
open scoped Topology Classical
noncomputable section

variable {B C T h k r w j m u N H L M : ℕ} {a b z v ε δ : ℝ}


lemma mass_limits (low : 2 ≤ B) (cy : cycle B T) (bound : NoHit.bracketed r a b)
    (le : m ≤ count T r) :
    mass B T r m ≤ 2*(count T r:ℝ)*b ∧
    mass B T r m ≤ (count T r:ℝ)*b + ((count T r:ℝ)-m)*a := by
  have d := bound B T low cy
  have v := mul_le_mul_of_nonneg_left d.2.2.1 (Nat.cast_nonneg (count T r))
  have p : 0 ≤ ∑ j ∈ range m, rate B T r j :=
    sum_nonneg fun _ _ => div_nonneg (sum_nonneg (fun _ _ => nn _)) (by positivity)
  rw [NoHit.early_eq cy] at d
  have u : (∑ j ∈ range (count T r-m), rate B T r (m+j)) ≤
      ((count T r:ℝ)-m)*a := by
    refine (sum_le_sum (g:=fun _ => a) (fun j hj => ?_)).trans_eq ?_
    · have len : m+j < count T r := by have := mem_range.mp hj;omega
      rw [rate_eq]
      exact (NoHit.cap cy rfl len).1.trans d.1
    rw [sum_scale,size,card_range,Nat.cast_sub le]
  have t := rate_total B T r
  rw [← sum_range_add_sum_Ico _ le,sum_Ico_eq_sum_range] at t
  unfold mass
  constructor <;> linarith only [p,t,u,v]

lemma harmonic (low : 2 ≤ B) (cy : cycle B T) (bound : NoHit.bracketed r a b)
    (nonneg : 0 ≤ b) :
    (a+b) * peak B T r ≤ 2*a*b := by
  obtain ⟨m,le,h⟩ := attained B T r
  obtain ⟨u,v⟩ := mass_limits low cy bound le
  have z := sub_nonneg.mpr (NoHit.limits_order bound).2
  rw [h,point,← mul_div_assoc,div_le_iff₀ (denom le)]
  change (a+b)*mass B T r m ≤ _
  linarith only [mul_le_mul_of_nonneg_left u z,mul_le_mul_of_nonneg_left v nonneg]

#print axioms harmonic

end
end FirstCurve
