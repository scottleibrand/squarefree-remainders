import Rigidity.BottomErase

/-! A linear cost bound tangent at zero-letter probability 7/18. The
strict gain suffices for a factor of 100 without recomputing an optimum
after each bottom erasure. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

private theorem reserve_log :
    -log (7/18) ≤ 946/1000 ∧ -log (11/36) ≤ 119/100 := by
  rw [← log_inv,← log_inv]
  constructor
  · apply (log_le_iff_le_exp (by norm_num : 0 < ((7:ℝ)/18)⁻¹)).mpr
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 946/1000) 7)
    norm_num [sum_range_succ,Nat.factorial]
  apply (log_le_iff_le_exp (by norm_num : 0 < ((11:ℝ)/36)⁻¹)).mpr
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 119/100) 7)
  norm_num [sum_range_succ,Nat.factorial]

theorem reserve_credit {t : ℝ} (ht : 1/3 ≤ t) (ht' : t ≤ 1/2) :
    7/5 * (stepCredit (.bothFree t) - 1 + 54/1000) ≤ log 2 / 2 * (1-t) := by
  have h := bottom_tangent (s := t) (t := 7/18) (by linarith) (by linarith)
    (by norm_num) (by norm_num)
  unfold bottomSlope at h
  rw [show stepCredit (.bothFree (7/18)) =
    -(7/18) * log (7/18) - (1-7/18) * log ((1-7/18)/2) by rfl] at h
  rw [show ((1:ℝ)-7/18)/2 = 11/36 by norm_num] at h
  linarith only [h,mul_le_mul_of_nonneg_left reserve_log.1 (show 0 ≤ t by linarith),
    mul_le_mul_of_nonneg_left reserve_log.2 (show 0 ≤ 1-t by linarith),
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0 ≤ 1-t by linarith),ht']

variable {k : ℕ} {L : SplitRows k} {i : Fin k} {A : SplitSet k} {v w : Slot k}
  {q : BitColumn k → ℝ} {τ : Equiv.Perm (Slot k)}

theorem bottom_reserve (ha : legalSplits L i A) (hb : splitBottom L w A) (hw : w ∈ A)
    (hq : q ∈ probVectors (BitColumn k))
    (hl : ∀ x, 0 < q x → branchLaw (childFree L A w false x) (childFree L A w true x)
      (retainedAtoms L τ q A w x)) :
    7/5 * (retainedScore L τ q A w - 1 + 54/1000) ≤
      log 2 / 2 * (∑ x, q x * (1 - retainedAtoms L τ q A w x 0)) := by
  rw [retainedScore_eq hq.1 hw]
  have e : (1:ℝ) - 54/1000 = ∑ x, q x * (1 - 54/1000) := by rw [← sum_mul,hq.2,one_mul]
  rw [show ∀ s : ℝ, s - 1 + 54/1000 = s - (1 - 54/1000) from fun s => by ring,e,← sum_sub_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rcases (hq.1 x).eq_or_lt with hx|hx
  · simp [←hx]
  rw [← mul_sub,mul_left_comm,mul_left_comm (log 2 / 2)]
  apply mul_le_mul_of_nonneg_left _ hx.le
  have h := hl x hx
  unfold branchLaw at h
  rw [ite_eq_left ⟨hb.free ha _ _,hb.free ha _ _⟩] at h
  obtain ⟨t,ht,ht',he⟩ := h
  rw [he,step_entropy]
  change _ ≤ log 2 / 2 * (1-t)
  linarith [reserve_credit ht ht']

end
end Rigidity
