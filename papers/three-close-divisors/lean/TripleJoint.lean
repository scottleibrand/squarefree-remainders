import TripleCompleteLower
import JointWalk

/- Both directions at the very same root, with the same constants.
   These statements have no outstanding geometric hypotheses. -/
namespace TripleCount
open Real Filter Finset TripleEntropy
open scoped Classical
noncomputable section

def predicted (N : ℕ) := log N - price (leadingCost root) (airyCost root) (polynomial root) N

theorem matched : Band exceptions predicted L :=
  upperSuffices rootSpec.range rootSpec.eq (upperGeometry rootSpec)

theorem matchedStrict : Band strict predicted L := (endpoints matched).1

theorem matchedDelta : Band
    (fun A N => (Ioc 0 N).filter fun n => StefPrime.delta (log A) n ≤ 2) predicted L :=
  (endpoints matched).2

theorem jointArithmetic (A ε : ℝ) (ha : 1 < A) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let R := (((Ioc 0 N).filter fun n => ∀ d e f : ℕ, d ∣ n → e ∣ n → f ∣ n →
        d < e → e < f → A * d ≤ f).card : ℝ)
      let t := log (log N)
      let y := log N - (leadingCost root * t + airyCost root * t^((1:ℝ)/3) +
        polynomial root * log t)
      exp (y - ε * log t) ≤ R ∧ R ≤ exp (y + ε * log t) :=
  matched A ha ε he
end
end TripleCount
#print axioms TripleCount.matched
#print axioms TripleCount.matchedStrict
#print axioms TripleCount.matchedDelta
#print axioms TripleCount.jointArithmetic
