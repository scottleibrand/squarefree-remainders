import AtomPrime
import PrimeInput.Check

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! The following is the sole point where the application uses
the external density theorem. See PrimeInput/SOURCES.md. -/

theorem prime_input : 0 < liminf proportion atTop := by
  have pos : 0 < (10:ℝ)/11 - Real.sqrt (13/22) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (13:ℝ)/22 by norm_num)]
  apply pos.trans_le
  refine base_two_nonWieferich_density.trans_eq ?_
  congr 1
  funext x
  unfold proportion
  congr 3
  ext p
  simp [qualifies]

theorem unconditional : noPositiveClaim := no_positive_of_frequency prime_input

end
end LocalLaw
