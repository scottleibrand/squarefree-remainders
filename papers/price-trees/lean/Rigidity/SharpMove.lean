import Rigidity.SharpMoveCompare
import Rigidity.SharpInsertU

namespace Rigidity
open Finset
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {τ : Equiv.Perm (Slot k)}

theorem sharp_move_beta (hk : 2 ≤ k) (hc : canonicalRows L) (h : SharpSeries L τ p) :
    (∀ v, 0 < sharpAdjusted L p v) ∧ 1/(1 + ∑ v, sharpAdjusted L p v) ≤ beta k := by
  apply sharpMove_from_insertion hk hc h
  intro M hm q hq A ha w hb hw v hd he
  exact sharpU_insert hk hm hq ha hb hw hd he

end Rigidity
