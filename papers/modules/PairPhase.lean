import PairStep
import PairTraceStepSum
import PairLfun

/-! A self-contained proof of the two-pole sum estimate used in the
square sieve. The coefficient recurrence comes from marking monic
polynomials. A single trace polynomial handles the even extensions. -/
namespace PairLocal

theorem two_poles : weil :=
  PairLfun.result (PairStep.eventual_bound PairStep.result)

#print axioms two_poles
end PairLocal
