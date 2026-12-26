import EdgeMean
import EdgeStatement

/-! A one-omission approximation to a finite sieve, uniformly over every allowed count. The estimate is evaluated at the odd input. -/
namespace EdgeLaw
open Finset Real Filter BinaryLayer Representation Spread PowerStatement JointStatement
open scoped Classical
noncomputable section
variable {h L k r n B T x y : ℕ} {δ η z : ℝ} {s t : Finset ℕ}

open ScreenStatement EdgeStatement

lemma formula (k n B T : ℕ) (le : k+1 ≤ H n) :
    prediction B T k n = estimate B T k n := by
  change (if 2*k ≤ H n then model B T k n else _) = _
  rw [estimate,predict,mix,show k+(H n-k-1)=H n-1 by omega]
  have e (s : Finset ℕ) : (EdgeStatement.weight (H n) k n s : ℝ) =
      size (Terminal.part (H n) (viable (H n) k n) s) := by
    unfold EdgeStatement.weight Terminal.part size
    rw [LayerStatement.trials_eq]
    congr 2
    ext t
    rw [mem_filter,mem_filter]
    rfl
  simp_rw [e, LayerStatement.trials_eq]
  rfl

lemma finite_ends (cy : cycle B T) (ep : 0 < η) (J : ℕ) :
    ∃ N, ∀ r, 0 < r → r ≤ J → ∀ n, Odd n → N ≤ H n →
      |truncated B r n - model B T r n| ≤ η ∧
      ∀ k, H n = k+r+1 → |truncated B k n - predict B T (H n) k r n| ≤ η := by
  induction J with
  | zero => exact ⟨0,fun r a b => False.elim (by omega)⟩
  | succ J ih =>
    obtain ⟨N,v⟩ := ih
    obtain ⟨M,u⟩ := local_ends cy (show 0 < J+1 by omega) ep
    refine ⟨N+M,fun r p l n o g => ?_⟩
    rcases eq_or_lt_of_le l with e|e
    · exact e ▸ u n o (by omega)
    exact v r p (by omega) n o (by omega)

theorem uniform : localLaw := by
  intro B T cy η ep
  obtain ⟨J,u⟩ := interior cy ep
  obtain ⟨N,v⟩ := finite_ends cy ep J
  refine ⟨N,fun n odd hn k kp le => ?_⟩
  rw [formula _ _ _ _ (by omega)]
  by_cases central : J ≤ k ∧ k+J ≤ H n
  · exact u n odd k central.1 central.2
  rw [estimate]
  split
  next => exact (v k kp (by omega) n odd hn).1
  next => exact (v (H n-k-1) (by omega) (by omega) n odd hn).2 k (by omega)

lemma contract {A U : ℕ} (fit : k+r ≤ h) (lo : 2^h ≤ n) (hp : k < h)
    (each : ∀ s ∈ layer h (k+r),
      |model B T r (target B n s)-model A U r (target A n s)| ≤ η) :
    |predict B T h k r n-predict A U h k r n| ≤ η := by
  have vp : 0 < size (viable h k n) := by
    rw [size]
    exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right ((Nat.mul_pos (Nat.choose_pos hp.le)
      (show 0 < h-k by omega)).trans_le (floor_count (by omega : 0 < h) lo)))
  rw [predict,predict,mix,mix,← sub_div,abs_div,abs_of_pos vp,div_le_iff₀ vp,
    ← Terminal.partition (F:= viable h k n) (filter_subset ..) fit,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro s m
  rw [← sub_mul,abs_mul,abs_of_nonneg (size_nonneg _)]
  exact mul_le_mul_of_nonneg_right (each s m) (size_nonneg _)

#print axioms uniform
#print axioms contract
end
end EdgeLaw
