import PairSieveStatement
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! CRT bound for the completed two-dimensional square-sieve sum.
Only a divisor of the squarefree core dividing both frequencies can
cancel the saving in this estimate. -/
namespace PairCRT
open PairSieve
noncomputable section

def completed {N : ℕ} [NeZero N] (h p q : ℕ) (t : ℤ) (c d : ZMod N) : ℂ :=
  ∑ v : ZMod N, ∑ j : ZMod N, (term h p q t v.val j.val : ℂ) *
    ZMod.stdAddChar (c*v+d*j)

def estimate : Prop :=
  ∀ {h p q : ℕ} [NeZero (h*p*q)] {t : ℤ} {W : Finset ℕ},
    0 < h → Good h W t → Aux h p t → Aux h q t → p ≠ q →
    ∀ c d : ZMod (h*p*q), ∃ e : ℕ, e ∣ core W ∧ e ∣ c.val ∧ e ∣ d.val ∧
      ‖completed h p q t c d‖ ≤
        9 * 3^W.card * ((h:ℝ)*p*q) / Real.sqrt (core W) * Real.sqrt e

end
end PairCRT
