import Rigidity.SharpAssembly
import Rigidity.SharpInsert

namespace Rigidity
open Real Finset SharpBeta
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {p : Prices k} {τ : Equiv.Perm (Slot k)}
  {v w u i j : Slot k}


theorem SharpSeries.ranges (H : SharpSeries L τ p) (hk : 2 ≤ k) (hc : canonicalRows L) :
    SharpRanges L τ p where
  pos := H.cone.1
  lo _ _ h := (H.ratio hk hc h).1
  hi _ _ h := (H.ratio hk hc h).2
  step := H.ratioB hk hc
  later := H.second hk hc

theorem sharp_remaining (hk : 4 ≤ k)
    (hs : ∀ (L : SplitRows k), canonicalRows L → SharpSavingLaw L) :
    separationThreshold k / beta k ≤ sharpUniform :=
  sharp_uniform_of_prices hk (fun _ hc _ S => S.ranges (by omega) hc) hs

end
end Rigidity
