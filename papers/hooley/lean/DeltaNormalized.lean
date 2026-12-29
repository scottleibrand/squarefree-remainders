import DeltaPair
import TauTotal

/-! All three arithmetic inputs to the fixed-width limit transfer. -/
noncomputable section
open Finset Real DeltaLimit Filter Topology
namespace DeltaOrder

theorem meanBound {x : ℕ → ℕ} (size : ∀ i, 0 < log (x i)) :
    MeanBound (fun _ => 1) x := by
  obtain ⟨c,hc,h⟩ := total_lower
  have hm := meanC_pos
  refine ⟨meanC/c,by positivity,?_⟩
  intro i u v
  have hL := size i
  have hx : 0 < (x i:ℝ) := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg _)).mp hL)
  have hT : 0 < total (fun _ => 1) (x i) := lt_of_lt_of_le (by positivity) (h _ hL)
  rw [div_le_iff₀ hT]
  refine (rawMean (x i) hL u v).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (h _ hL) (by positivity))
  apply le_of_eq
  field_simp

theorem normalizedPair {x : ℕ → ℕ} (size : ∀ i, 0 < log (x i)) :
    PairEstimate (fun _ => 1) x :=
  arithmetic (fun _ => zero_le_one) size (meanBound size) (cosineBound size)

#print axioms meanBound
#print axioms normalizedPair
#print axioms DeltaLimit.total_along
end DeltaOrder
