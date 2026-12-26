import FirstWeightsBand

/-! Summing complete bands leaves a lower part whose rates lie between
the all-period test and the next waiting probability. -/
namespace FirstWeights
open Finset Filter Representation Spread PrefixStatement
open FirstWeightsStatement
open ZeroStatement (earlyModel lateModel)
open DyadicLaw (avg)
open DyadicStatement (input block)
open scoped Topology Classical
noncomputable section

variable {B T h k q t j i n x y m : ℕ} {a b z v ε δ : ℝ}
variable {D : ℕ → ℝ}


def remain (B T q : ℕ) : ℝ :=
  (∑ j ∈ range (2^q), NoHit.frequency B T 1 j) / (2:ℝ)^T

lemma split (B : ℕ) (e : q+t=T) :
    lateModel B T 0 = partialMean (prediction B) t + remain B T q := by
  induction t generalizing q with
  | zero =>
    rw [Nat.add_zero] at e
    rw [partialMean,sum_range_zero,zero_add,remain,e,NoHit.late_eq,zero_add,one_mul,
      avg,Nat.cast_pow,Nat.cast_ofNat]
  | succ t ih =>
    rw [ih (show q+1+t=T by omega),remain,remain,batch B e,partialMean,partialMean,sum_range_succ]
    have s : (2:ℝ)^T = 2^q * 2^(t+1) := by rw [← e,pow_add]
    rw [s]
    field_simp
    ring

lemma finite (B T : ℕ) :
    lateModel B T 0 = partialMean (prediction B) T + prediction B T / (2:ℝ)^T := by
  rw [split B (Nat.zero_add T),remain,pow_zero,sum_range_one,initial]

lemma freq_mono (B T : ℕ) : Monotone (NoHit.frequency B T 1) := by
  have u := FirstCurve.rate_mono B T 0
  have w : FirstCurveStatement.rate B T 0 = NoHit.frequency B T 1 := by
    funext i
    simpa only [zero_add,one_mul] using FirstCurve.rate_eq B T 0 i
  rwa [w] at u

lemma finite_bounds (B : ℕ) (lt : m < T) :
    prediction B T / (2:ℝ)^m ≤ lateModel B T 0 - partialMean (prediction B) m ∧
    lateModel B T 0 - partialMean (prediction B) m ≤ prediction B (m+1) / (2:ℝ)^m := by
  let q := T-(m+1)
  have e : q+(m+1)=T := Nat.sub_add_cancel lt
  have eq : q+1+m=T := by omega
  have f (j : ℕ) (l : j ∈ range (2^(q+1))) :
      prediction B T ≤ NoHit.frequency B T 1 j ∧
        NoHit.frequency B T 1 j ≤ prediction B (m+1) := by
    have pos : (0:ℕ) < 2^q := by positivity
    have a : 2^q ≤ 2^(q+1)-1 := by rw [pow_succ];omega
    rw [← initial,← band B e a (by rw [pow_succ];omega)]
    exact ⟨freq_mono B T (Nat.zero_le _),freq_mono B T (by have := mem_range.mp l;omega)⟩
  have lo := sum_le_sum (fun j l => (f j l).1)
  have hi := sum_le_sum (fun j l => (f j l).2)
  rw [sum_scale,size,card_range,Nat.cast_pow,Nat.cast_ofNat] at lo hi
  rw [split B eq,add_sub_cancel_left,remain,
    show (2:ℝ)^T = 2^(q+1)*2^m by rw [← pow_add,eq]]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm (prediction B T),mul_right_comm]
    exact mul_le_mul_of_nonneg_right lo (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ 2^m)).trans_eq (by ring)

#print axioms finite
#print axioms finite_bounds

end
end FirstWeights
