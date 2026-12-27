import DefectPrefixes

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section
variable {B R n m p : ℕ} {J U S P : Finset ℕ} {Z Y σ ε : ℝ}
open ShiftGap
variable {X η κ C a γ : ℝ} {L H i : ℕ}

open ExceptionQuestion

lemma large_fails (enough : 1 ≤ (η/2)*log X)
    (xp : 0 < X) (nx : (n:ℝ) ≤ X) (high : X^η < n) (f : exceptional n) :
    shortfall X (η/2) 0 n := by
  let L := ⌊(η/2)*log X⌋₊+1
  have upper : (L:ℝ) ≤ η*log X := by
    unfold L
    push_cast
    linarith [Nat.floor_le (zero_le_one.trans enough)]
  have le : (2:ℝ)^L ≤ X^η := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow xp]
    nlinarith only [upper,Nat.cast_nonneg (α:=ℝ) L,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have legal : 2^L < n := by exact_mod_cast le.trans_lt high
  refine ⟨f.1,nx,L,legal,?_,?_⟩
  · unfold L;push_cast
    exact (Nat.lt_floor_add_one _).le
  have zero : successes n L = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    have := mem_range.mp a
    exact f.2 ⟨_,lt_of_le_of_lt (Nat.pow_le_pow_right (by decide)
      (show 1+i ≤ L by omega)) legal,b⟩
  simp [zero]

#print axioms large_fails
end
end Defect
