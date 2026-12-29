import Rigidity.LowerOrderValue
import Rigidity.LowerOrderStep
import Rigidity.ExchSubState
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
namespace SharpBeta
variable {L : SplitRows 3} {p : Prices 3}

def ratio := log (3/2) / log (2 / (exp 1 - 1))

theorem ratio_lower : 2 ≤ ratio := by
  have hp : 0 < exp 1 - 1 := by linarith [exp_one_gt_d9]
  have ht : 1 < 2 / (exp 1 - 1) := (one_lt_div hp).mpr (by linarith [exp_one_lt_three])
  have hu : 2 / (exp 1 - 1) ≤ 6/5 := (div_le_iff₀ hp).mpr (by linarith [exp_one_gt_d9])
  rw [ratio,le_div_iff₀ (log_pos ht),log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  linarith [log_le_sub_one_of_pos (zero_lt_one.trans ht),log_two_lt_d9,log_three_gt_d9]

theorem ratio_pos : 0 < ratio := lt_of_lt_of_le (by norm_num) ratio_lower

theorem ratio_equal :
    ratio * log (2 + exp ((log 3 - log 2) / ratio)) = log 3 - log 2 + ratio := by
  have hp : 0 < exp 1 - 1 := by linarith [exp_one_gt_d9]
  have he : ratio * log (2 / (exp 1 - 1)) = log 3 - log 2 := by
    have ht : 1 < 2 / (exp 1 - 1) := (one_lt_div hp).mpr (by linarith [exp_one_lt_three])
    rw [ratio,div_mul_cancel₀ _ (log_pos ht).ne',log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  have hf : (log 3 - log 2) / ratio = log (2 / (exp 1 - 1)) :=
    (div_eq_iff ratio_pos.ne').mpr (by rw [mul_comm,he])
  rw [hf,exp_log (by positivity),
    show 2+2/(exp 1-1) = 2/(exp 1-1)*exp 1 by field_simp; ring,
    log_mul (by positivity) (exp_pos _).ne',log_exp,mul_add,he,mul_one]

def dual : Prices 3 := fun i => if i = 0 then 1 else ratio

@[simp] theorem dual_zero : dual 0 = 1 := by simp [dual]
@[simp] theorem dual_one : dual 1 = ratio := by simp [dual]

theorem ancestor (i j : Slot 3) : splitAncestor L i j ↔ i = 0 ∧ j = 1 := by
  have ht (u : Slot 3) (h : u < 0) : False := Nat.not_lt_zero u.val h
  fin_cases i <;> fin_cases j <;> norm_num [splitAncestor]
  all_goals intro u h; exact (ht u h).elim

theorem direct (i j : Slot 3) : directSplit L i j ↔ i = 0 ∧ j = 1 := by
  simp [directSplit,ancestor]

theorem dual_cone : lowerCone L dual := by
  refine ⟨fun i => ?_,fun i j h => ?_⟩
  · unfold dual
    split
    · exact zero_lt_one
    exact ratio_pos
  obtain ⟨rfl,rfl⟩ := (ancestor _ _).mp h
  rw [dual_zero,dual_one];linarith [ratio_lower]

theorem dual_sorted (i j : Slot 3) (h : dual i < dual j) :
    (1 : Equiv.Perm (Slot 3)) i < (1 : Equiv.Perm (Slot 3)) j := by
  change i < j
  fin_cases i <;> fin_cases j <;> norm_num [dual] at *
  linarith [ratio_lower]

def critical := (log 3 - 1) / (1 + ratio)
theorem critical_pos : 0 < critical :=
  div_pos (by linarith [log_three_gt_d9]) (by linarith [ratio_lower])

theorem critical_small : critical ≤ 39/1000 := by
  rw [critical,div_le_iff₀ (by linarith [ratio_lower])]
  linarith [ratio_lower,log_three_lt_d9]

theorem critical_eq : (1+ratio)*critical = log 3-1 :=
  mul_div_cancel₀ _ (by linarith [ratio_lower])
end SharpBeta
end
end Rigidity
