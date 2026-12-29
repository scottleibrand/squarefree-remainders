import DeltaMean
import DeltaPairWeight
import DeltaCosine

/-! The full unweighted two-frequency estimate before normalization. -/
noncomputable section
open Finset Real DeltaLimit
namespace DeltaOrder

lemma prime_total (x : ℕ) (u v : ℝ) :
    (∑ p ∈ x.primesLE, pairFn (log x)⁻¹ u v p / (p:ℝ)) =
      ampSum (primes x) (recWeight (fun _ => 1)) (angle x) |u| |v| := by
  have h : primes x = x.primesLE := by
    rw [primes_eq]
    ext p
    rw [Nat.mem_primesLE,Nat.mem_primesBelow,Nat.lt_succ_iff]
  rw [h,ampSum]
  refine sum_congr rfl fun p hp => ?_
  rw [prime_pair (Nat.mem_primesLE.mp hp).2,recWeight]
  ring

def meanC := logCost * exp 72
lemma meanC_pos : 0 < meanC := mul_pos logCost_pos (exp_pos _)

theorem rawMean (x : ℕ) (hx : 0 < log x) (u v : ℝ) :
    (∑ n ∈ Icc 1 x, weight (fun _ => 1) n *
       (‖phi n (log x)⁻¹ u‖ * ‖phi n (log x)⁻¹ v‖)) ≤
       meanC * ((x:ℝ) * (log x)^3) *
        exp (ampSum (primes x) (recWeight (fun _ => 1)) (angle x) |u| |v| -
          4*log (log x)) := by
  have h := upper_mean (admissible_pair (log x)⁻¹ u v) hx
  rw [prime_total] at h
  refine le_trans (le_of_eq (sum_congr rfl (fun n hn =>
    pair_eq (by have := (mem_Icc.mp hn).1; omega : n ≠ 0) _ _ _))) (h.trans_eq ?_)
  rw [exp_sub,show exp (4*log (log x)) = (log x)^4 by
    rw [← exp_log hx] -- simplify the logarithm of the exponential first
    rw [log_exp,← Real.exp_nat_mul]
    norm_num, meanC]
  field_simp

theorem rawPair : ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ, 0 < Real.log x →
    ∀ u v : ℝ, |u * (Real.log x)⁻¹| ≤ B → |v * (Real.log x)⁻¹| ≤ B →
    (∑ n ∈ Finset.Icc 1 x, weight (fun _ => 1) n *
       (‖phi n (Real.log x)⁻¹ u‖ * ‖phi n (Real.log x)⁻¹ v‖)) ≤
       C * ((x:ℝ) * (Real.log x)^3) * kernel (u,v) := by
  intro B hB
  obtain ⟨E,hE,he⟩ := band_cosine (2*B) (by positivity)
  have hm := meanC_pos
  refine ⟨meanC * exp (5*E),by positivity,?_⟩
  intro x hx u v hu hv
  have convert (t : ℝ) (h : |t*(log x)⁻¹| ≤ B) : |t| ≤ B * log x := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hx), ← div_eq_mul_inv] at h
    exact (div_le_iff₀ hx).mp h
  have hn (p : ℕ) (_ : p ∈ primes x) : 0 ≤ recWeight (fun _ => 1) p :=
    div_nonneg zero_le_one (Nat.cast_nonneg _)
  have sep := separated hn (convert u hu) (convert v hv) hE
    (fun t ht => he x hx t (by rw [mul_assoc]; exact ht))
  refine (rawMean x hx u v).trans ((mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr sep) (by positivity)).trans_eq ?_)
  rw [exp_add,exp_log (by unfold kernel; positivity)]
  ring

#print axioms rawMean
#print axioms rawPair
end DeltaOrder
