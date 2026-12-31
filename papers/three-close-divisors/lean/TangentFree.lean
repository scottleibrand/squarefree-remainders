import TangentRegular
namespace Tangent
open Real MeasureTheory Set Filter
noncomputable section
variable {v η : ℝ} {V : ℝ → ℝ}

def integrate (f : ℝ → ℝ) (x : ℝ) := ∫ y in Ioi x, f y

lemma EndLaw.integrate (h : EndLaw v η V) :
    EndLaw v η (Tangent.integrate V) := by
  have r := h.env.tail h.down
  refine ⟨h.gap,h.pos,fun _ => integral_nonneg h.nn,?_,?_⟩
  · intro x z hz
    unfold Tangent.integrate
    rw [shiftIoi V (x+z) z, add_sub_cancel_right,←integral_mul_const]
    apply integral_mono ((r x).mul_const _) (shiftTailInt r z x)
    exact fun y => by dsimp;rw [add_comm z];exact h.slow y z hz
  intro x z hz
  unfold Tangent.integrate
  rw [shiftIoi V (x+z) z, add_sub_cancel_right,←integral_mul_const]
  apply integral_mono (shiftTailInt r z x) ((r x).mul_const _)
  exact fun y => by dsimp;rw [add_comm z];exact h.fast y z hz

/-- Absorb all unrestricted future slots into the terminal density. -/
def free (v η T : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => exp (-v*x-η*|x-T|)
  | n+1 => integrate (free v η T n)

theorem freeLaw (he : 0 ≤ η) (g : η < v) (T : ℝ) (n : ℕ) :
    EndLaw v η (free v η T n) := by
  induction n with
  | succ n ih => exact ih.integrate
  | zero =>
    rw [free]
    refine ⟨g,he,fun _ => (exp_pos _).le,?_,?_⟩
    · intro x z hz
      have a := abs_add_le (x-T) z
      rw [abs_of_nonneg hz,show x-T+z=x+z-T by ring] at a
      rw [←exp_add]
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left a he]
    intro x z hz
    have a := abs_sub (x+z-T) z
    rw [abs_of_nonneg hz,show x+z-T-z=x-T by ring] at a
    rw [←exp_add]
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left a he]

end
end Tangent
#print axioms Tangent.freeLaw
