import TripleAggregate
namespace TripleCount
open Real Finset TripleEntropy
noncomputable section

/-- Evaluate the supporting line at the *perturbed* gap, so no estimate
for a Taylor remainder or second derivative of the cutoff is necessary. -/
lemma logShift {v a b : ℝ} (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) :
    -loss v a + (v-b⁻¹)*(a-b) ≤ log (v*b)+1-v*b := by
  have z := log_le_sub_one_of_pos (div_pos (mul_pos hv ha) (mul_pos hv hb))
  rw [log_div (mul_pos hv ha).ne' (mul_pos hv hb).ne',mul_div_mul_left _ _ hv.ne',
    div_eq_mul_inv] at z
  unfold loss
  linarith only [z,mul_inv_cancel₀ hb.ne']

def logStep (v u : ℝ) := log (v*u) + 1 - v*u

/-- The first side moves the wall down, the second brings it back up.
The signed product hypothesis is automatic at every unchanged gap. -/
theorem shiftSide {v ξ : ℝ} (hv : 0 < v) (a d z : ℕ → ℝ)
    (j k : ℕ) (ord : j ≤ k) (hp : ∀ i ∈ Ico j k, 0 < a i ∧ 0 < d i)
    (step : ∀ i ∈ Ico j k, a i-d i = z (i+1)-z i)
    (rate : ∀ i ∈ Ico j k, ((d i)⁻¹-ξ)*(a i-d i) ≤ 0) :
    -(∑ i ∈ Ico j k, loss v (a i)) + (v-ξ)*(z k-z j) ≤
      ∑ i ∈ Ico j k, logStep v (d i) := by
  rw [←sum_Ico_sub z ord,←sum_neg_distrib,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [←step i hi]
  refine le_trans ?_ (logShift hv (hp i hi).1 (hp i hi).2)
  linarith only [rate i hi]

theorem refunded {v ε L₀ : ℝ} (hv : 0 < v) (a d z : ℕ → ℝ)
    {j r : ℕ} (jr : j ≤ r) (hp : ∀ i < r, 0 < a i ∧ 0 < d i)
    (step : ∀ i < r, a i-d i = z (i+1)-z i)
    (initial : z 0 = 0) (peak : z j = L₀/2) (last : z r = 0)
    (early : ∀ i < j, ((d i)⁻¹-(1/log 3+ε))*(a i-d i) ≤ 0)
    (late : ∀ i ∈ Ico j r, ((d i)⁻¹-(v-ε))*(a i-d i) ≤ 0) :
    -(∑ i ∈ range r, loss v (a i)) + (refund v-ε)*L₀ ≤
      ∑ i ∈ range r, logStep v (d i) := by
  have one := shiftSide (ξ:=1/log 3+ε) hv a d z 0 j (Nat.zero_le _)
    (fun i hi => hp i ((mem_Ico.mp hi).2.trans_le jr))
    (fun i hi => step i ((mem_Ico.mp hi).2.trans_le jr))
    (fun i hi => early i (mem_Ico.mp hi).2)
  have two := shiftSide hv a d z j r jr (fun i hi => hp i (mem_Ico.mp hi).2)
    (fun i hi => step i (mem_Ico.mp hi).2) late
  rw [initial,peak,Nat.Ico_zero_eq_range] at one
  rw [last,peak] at two
  rw [←sum_range_add_sum_Ico (fun i => loss v (a i)) jr,
    ←sum_range_add_sum_Ico (fun i => logStep v (d i)) jr,refund]
  linarith only [one,two]
end
end TripleCount
#print axioms TripleCount.refunded
