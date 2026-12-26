import FirstCurveSelect

/-! Cumulative grid values. The bins left unread at the end of the
block have the smallest predicted failure rates. -/
namespace FirstCurve
open Finset Filter Representation Spread PowerStatement PrefixStatement
open ScreenStatement DyadicStatement
open NoHit (blank raw frequency)
open ZeroStatement (lateModel earlyModel loss)
open FirstCurveStatement
open scoped Topology Classical
noncomputable section

variable {B C T h k r w j m u N H L M : ℕ} {a b z v ε δ : ℝ}

open DyadicLaw (avg)

lemma count_pos (T r : ℕ) : 0 < count T r := pow_pos (by decide) _

lemma rate_eq (B T r j : ℕ) :
    rate B T r j = frequency B ((r+1)*T) (r+1) j := by
  have swap (x : ℕ) (s : Finset ℕ) :
      (BinaryLayer.test B x s ∧ j < BinaryLayer.value s) ↔
      j < BinaryLayer.value s ∧ BinaryLayer.test B x s := and_comm
  rw [rate,NoHit.same,frequency]
  apply congrArg (avg (modulus B))
  funext x
  simp only [NoHit.upper,NoHit.page,mem_filter,and_assoc,swap]
  rfl

lemma rate_mono (B T r : ℕ) : Monotone (rate B T r) := by
  intro i j hij
  rw [rate_eq,rate_eq,frequency,frequency,avg,avg]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro x _
  by_cases c : ∃ s ∈ NoHit.page B ((r+1)*T) (r+1) x, j < BinaryLayer.value s
  · obtain ⟨s,m,l⟩ := c
    have y : ∃ s ∈ NoHit.page B ((r+1)*T) (r+1) x, i < BinaryLayer.value s :=
      ⟨s,m,hij.trans_lt l⟩
    rw [NoHit.upper,no (not_not.mpr y)]
    exact nn _
  rw [NoHit.upper,NoHit.upper,yes c]
  exact flag_le_one _

lemma rate_total (B T r : ℕ) :
    ∑ j ∈ range (count T r), rate B T r j = (count T r:ℝ) * lateModel B T r := by
  rw [NoHit.late_eq,avg,count,mul_div_cancel₀ _ (by positivity : ((2^((r+1)*T):ℕ):ℝ) ≠ 0)]
  exact sum_congr rfl fun i _ => rate_eq B T r i

lemma initial_bound {g : ℕ → ℝ} (mono : Monotone g) (le : m ≤ M)
    (total : ∑ j ∈ range M, g j = M * z) :
    ∑ j ∈ range m, g j ≤ m * z := by
  rcases le_total (g m) z with h|h
  · refine (sum_le_sum (s:=range m) (fun i hi => (mono (mem_range.mp hi).le).trans h)).trans_eq ?_
    rw [sum_scale,size,card_range]
  have tail : ((M-m:ℕ):ℝ) * z ≤ ∑ j ∈ range (M-m), g (m+j) := by
    refine le_trans (le_of_eq ?_) (sum_le_sum (s:=range (M-m))
      (fun i _ => h.trans (mono (Nat.le_add_right m i))))
    rw [sum_scale,size,card_range]
  rw [← sum_range_add_sum_Ico g le] at total
  rw [sum_Ico_eq_sum_range] at total
  rw [Nat.cast_sub le] at tail
  linarith only [tail,total]

lemma denom (le : m ≤ count T r) : 0 < 2 * (count T r:ℝ) - m := by
  have p : (0:ℝ) < count T r := Nat.cast_pos.mpr (count_pos _ _)
  linarith only [p,(Nat.cast_le (α:=ℝ)).mpr le]

lemma grid_range (B : ℕ) (le : m ≤ count T r) :
    lateModel B T r ≤ point B T r m ∧ point B T r m ≤ peak B T r := by
  have a := initial_bound (rate_mono B T r) le (rate_total B T r)
  refine ⟨?_,Finset.le_sup' (point B T r) (mem_range.mpr (Nat.lt_succ_of_le le))⟩
  rw [point,le_div_iff₀ (denom le)]
  linarith only [a]

lemma attained (B T r : ℕ) : ∃ m ≤ count T r, peak B T r = point B T r m := by
  obtain ⟨m,mem,h⟩ := Finset.exists_mem_eq_sup'
    (nonempty_range_iff.mpr (Nat.succ_ne_zero (count T r))) (point B T r)
  exact ⟨m,Nat.le_of_lt_succ (mem_range.mp mem),h⟩

#print axioms grid_range
#print axioms attained

end
end FirstCurve
