import ProbeModel
import Mathlib.Data.Nat.Squarefree

/-! Every selected shift must fail on this odd input. -/
namespace Probe

def blocked (S : Finset ℕ) (n : ℕ) := Odd n ∧ ∀ h ∈ S, ¬Squarefree (n-h)

end Probe
