import DefectInterval

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section

open ShiftGap ExceptionQuestion

theorem half (v : SquareCap) (pos : 0 < Envelope.θ) : atMost E (1/2) := by
  intro γ hi
  let η := min (1/2) ((γ-1/2)/3)
  have ep : 0 < η := lt_min (by norm_num) (by linarith)
  have eu : η ≤ 1/2 := min_le_left ..
  have eg : 1/2 + 3*η ≤ γ := by linarith only [show η ≤ (γ-1/2)/3 from min_le_right ..]
  obtain ⟨N,h⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (interval v pos ep eu))
  refine ⟨2+N,by positivity,?_⟩
  intro X xp
  have xl : (1:ℝ) ≤ X := Nat.one_le_cast.mpr xp
  rcases le_total N X with b|b
  · have s := h X b 0 X xp (by simp)
    have eq : Ioc 0 X = Icc 1 X := by ext;simp;omega
    rw [zero_add,eq,Real.sqrt_eq_rpow,mul_assoc,←rpow_add (by positivity)] at s
    exact s.trans (mul_le_mul (le_add_of_nonneg_right (Nat.cast_nonneg N))
      (rpow_le_rpow_of_exponent_le xl eg) (by positivity) (by positivity))
  have bd : E X ≤ (X:ℝ) := Nat.cast_le.mpr ((card_filter_le ..).trans (by rw [Nat.card_Icc];omega))
  apply (bd.trans (Nat.cast_le.mpr b)).trans
  exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_rpow xl (by linarith)))

#print axioms half
end
end Defect
