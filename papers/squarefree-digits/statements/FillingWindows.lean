import FillingGeometry
import FillingConvert

/-! A block estimate at every fixed positive density of free bits. -/
namespace Preset
open Finset ZMod AddChar BinaryLayer
open scoped ComplexConjugate Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {D : ℕ} [NeZero D] {H k i j b r l m a n p : ℕ} {s t u v : Finset ℕ}

namespace Filling
open RadicalSieve
open BinaryLayer.Switch
variable {U : ℝ} {K d q N Z : ℕ} {x y : ℤ}


theorem windows (rb : RowBound) (g : ℕ) : Window g (4*(g+1)) := by
  obtain ⟨K,strip⟩ := strip_bound rb (show 0 < 4*(g+1)+1 by omega)
  refine ⟨constant (4*(g+1)) K (4*(g+1)+1),by unfold constant;positivity,?_⟩
  intro r rp s sub many
  obtain ⟨i,wi⟩ := inner rp sub many
  have bp : 0 < (g+1)*r := by positivity
  have up : 2 ≤ (2:ℝ)^(2*((g+1)*r)) := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ 2*((g+1)*r))
  have low : (2:ℝ)^((g+1)*r+1) ≤ 2^(2*((g+1)*r)) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  exact convert_count (pairs strip up low (outer rp) sub bp rp wi (lower g r) (diagonal many))

#print axioms windows
end Filling

end
end Preset
