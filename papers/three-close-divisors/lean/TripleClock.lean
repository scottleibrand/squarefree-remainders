import TripleMarks
namespace TripleCount
open Real Finset
noncomputable section

/-- z i is the accumulated deviation immediately before gap i, indexed from zero. -/
lemma parts (r z : ℕ → ℝ) (v : ℝ) (N : ℕ) :
    ∑ i ∈ range N, (r i-v)*(z (i+1)-z i) =
    (∑ i ∈ range N, (r i-r (i+1))*z (i+1)) +
      (r N-v)*z N - (r 0-v)*z 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,sum_range_succ,ih];ring

def tiltCost (v t : ℝ) (d : ℕ → ℝ) (N : ℕ) :=
  -(1-v)*t - N*log v + ∑ i ∈ range N, (log (v*d i) + 1 - v*d i)

def charge (d z : ℕ → ℝ) (N : ℕ) :=
  ∑ i ∈ range N, ((d i)⁻¹-(d (i+1))⁻¹)*z (i+1)

def proposal (d x : ℕ → ℝ) (N : ℕ) :=
  ∏ i ∈ range N, ((d i)⁻¹ * exp (-(x i/d i)))

/-- Includes survival from the final arrival through t under the original
unit-rate clock. The proposal samples just N gaps, with no survival test. -/
theorem clockRatio {v : ℝ} (hv : 0 < v) (t : ℝ) (N : ℕ) (d x z : ℕ → ℝ)
    (hd : ∀ i < N, 0 < d i) (last : (d N)⁻¹ = v)
    (start : z 0 = 0) (step : ∀ i < N, z (i+1)-z i = x i-d i) :
    exp (-t) = proposal d x N *
      exp (tiltCost v t d N + charge d z N + v*((∑ i ∈ range N, x i)-t)) := by
  have a := parts (fun i => (d i)⁻¹) z v N
  rw [last,start,sub_self,zero_mul,add_zero,mul_zero,sub_zero] at a
  have localId (i : ℕ) (hi : i ∈ range N) :
      log ((d i)⁻¹) + -(x i/d i) + (log (v*d i)+1-v*d i) +
      ((d i)⁻¹-v)*(z (i+1)-z i) + v*x i = log v := by
    have p := hd i (mem_range.mp hi)
    rw [step i (mem_range.mp hi),log_inv,log_mul hv.ne' p.ne']
    field_simp
    ring
  have totals := sum_congr (s₁:=range N) rfl localId
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum] at totals
  have pe : proposal d x N =
      exp (∑ i ∈ range N, (log ((d i)⁻¹) + -(x i/d i))) := by
    rw [exp_sum]
    exact prod_congr rfl fun i h => by
      rw [exp_add,exp_log (inv_pos.mpr (hd i (mem_range.mp h)))]
  rw [pe,←exp_add,tiltCost,charge,←a,sum_add_distrib]
  apply congrArg exp
  linarith

end
end TripleCount
#print axioms TripleCount.clockRatio

namespace TripleCount
open Real Finset

theorem terminalCost {v : ℝ} (hv : 0 < v) (t : ℝ) (N : ℕ) (d x z : ℕ → ℝ)
    (hd : ∀ i < N, 0 < d i) (last : (d N)⁻¹ = v)
    (start : z 0 = 0) (step : ∀ i < N, z (i+1)-z i = x i-d i)
    (finish : ∑ i ∈ range N, x i ∈ Set.Icc (t-1) t) :
    let W := proposal d x N * exp (tiltCost v t d N + charge d z N)
    W * exp (-v) ≤ exp (-t) ∧ exp (-t) ≤ W := by
  intro W
  have hw : 0 ≤ W := mul_nonneg (prod_nonneg fun i hi =>
    mul_nonneg (inv_nonneg.mpr (hd i (mem_range.mp hi)).le) (exp_pos _).le) (exp_pos _).le
  have eq : exp (-t) = W * exp (v*((∑ i ∈ range N, x i)-t)) := by
    rw [clockRatio hv t N d x z hd last start step,exp_add (tiltCost _ _ _ _ + _),←mul_assoc]
  rw [eq]
  exact ⟨mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [finish.1])) hw,
    mul_le_of_le_one_right hw (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hv.le (sub_nonpos.mpr finish.2)))⟩
end TripleCount
#print axioms TripleCount.terminalCost
