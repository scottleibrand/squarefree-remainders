import PresetPair

/-! Taking the window width sufficiently large witnesses any fixed
positive proportion of free digits. -/
namespace Preset
open Finset ZMod AddChar BinaryLayer
open scoped ComplexConjugate Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {D : ℕ} [NeZero D] {H k i j b r l m a n p : ℕ} {s t u v : Finset ℕ}

namespace Filling

open BinaryLayer.Switch
variable {U : ℝ} {K d q N Z : ℕ} {x y : ℤ}


def fraction (ε : ℝ) := fun H f : ℕ => ε*H ≤ f

lemma slack {ε : ℝ} (ep : 0 < ε) :
    ∃ g : ℕ, ∀ H f, fraction ε H f → dense g (4*(g+1)) H f := by
  obtain ⟨g,z⟩ := exists_nat_gt ((5:ℝ)/ε)
  rw [div_lt_iff₀ ep] at z
  refine ⟨g,?_⟩
  intro H f h
  unfold fraction at h
  have e : 5*(H:ℝ) ≤ g*(f:ℝ) := by
    have v := mul_le_mul_of_nonneg_right z.le (Nat.cast_nonneg (α:=ℝ) H)
    have t := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg g)
    linarith only [v,t]
  have w : 5*H ≤ g*f := by exact_mod_cast e
  have z' := Nat.mul_le_mul_left (4*(g+1)) w
  unfold dense
  linarith only [z',Nat.zero_le (g*H),Nat.zero_le (g*f),Nat.zero_le f,Nat.zero_le H]

#print axioms slack
end Filling

end
end Preset
