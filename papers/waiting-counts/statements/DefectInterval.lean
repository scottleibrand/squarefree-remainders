import DefectException

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section
variable {B R n m p : ℕ} {J U S P : Finset ℕ} {Z Y σ ε : ℝ}
open ShiftGap
variable {X η κ C a γ : ℝ} {L H i : ℕ}

open ExceptionQuestion

theorem interval (v : SquareCap) (pos : 0 < Envelope.θ) (ep : 0 < η) (eu : η ≤ 1/2) :
    ∀ᶠ X : ℝ in atTop, ∀ B R : ℕ, 0 < R → ((B+R:ℕ):ℝ) ≤ X →
      (((Ioc B (B+R)).filter exceptional).card:ℝ) ≤ 2 * √R * X^(3*η) := by
  have kp := half_pos ep
  filter_upwards [prefixes v ep eu pos kp,eventually_ge_atTop 1,
    (tendsto_log_atTop.const_mul_atTop kp).eventually (eventually_ge_atTop 1)]
    with X bound xp big
  intro B R rp ru
  let S := (Ioc B (B+R)).filter (shortfall X (η/2) 0)
  have px := zero_lt_one.trans_le xp
  have sub : (Ioc B (B+R)).filter exceptional ⊆ Ioc 0 ⌊X^η⌋₊ ∪ S := by
    intro n hn
    obtain ⟨g,f⟩ := mem_filter.mp hn
    have h := mem_Ioc.mp g
    rcases le_or_gt (n:ℝ) (X^η) with lo|hi
    · exact mem_union_left _ (mem_Ioc.mpr ⟨by omega,Nat.le_floor lo⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨g,large_fails big px ((Nat.cast_le.mpr h.2).trans ru) hi f⟩)
  have b := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans (card_union_le ..))
  rw [Nat.cast_add,Nat.card_Ioc,Nat.sub_zero] at b
  have p : (R:ℝ) ≤ X := (Nat.cast_le.mpr (Nat.le_add_left ..)).trans ru
  have l : (⌊X^η⌋₊:ℝ) ≤ √R * X^(3*η) := by
    apply (Nat.floor_le (by positivity : 0 ≤ X^η)).trans
    exact (rpow_le_rpow_of_exponent_le xp (by linarith : η ≤ 3*η)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_sqrt.mpr (by exact_mod_cast rp)))
  rw [mul_assoc,two_mul]
  exact b.trans (add_le_add l (bound B R rp p))

#print axioms interval
end
end Defect
