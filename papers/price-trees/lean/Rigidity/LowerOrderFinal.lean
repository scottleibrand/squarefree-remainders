import Rigidity.LowerOrderAtScale
import Rigidity.ExchSub

namespace Rigidity

/-- A single conditional-entropy order over all stages, with edge prices in
[7/5,50] and no scale-dependent loss in the number of rows. -/
theorem lower_order_at_scale {z : ℝ} (hz : limitingExponent z) : lowerOrderAtScale z :=
  lower_order_of_submod lowerSubmod_proof hz

end Rigidity
