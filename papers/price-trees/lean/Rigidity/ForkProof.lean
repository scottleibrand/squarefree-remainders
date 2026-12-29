import Rigidity.ForkOpt
import Rigidity.ConvAttainment

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

theorem pressOpt_fork {n : ℕ} {L : SplitRows k} {p : Prices k} {C : PressCuts p}
    (hc : canonicalRows L) (hn : n ≤ k-1) (hp : p ∈ conePrices L) (hpos : ∀ i, 0 < p i)
    (hl : pressLocalUpper k) (a : Finset (Slot k) → ℝ → BitColumn k → ℝ) (legal : ∀ U t, a U t ∈ splitLaws L n)
    (best : ∀ U, pressPiece L U → ∀ t, pressFloor p U t →
    ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t (a U t)) :
    (∀ i : Slot k, i.val < n → ∀ t, 0 ≤ t → (7/5)*t ≤ p i →
    let A := pressChild L i false
    let B := pressChild L i true
    let U := pressBranch L i
    C.objective L A (p i) (a A (p i)) + C.objective L B (p i) (a B (p i)) -
      p i * pressD (pressReward t / p i) *
        pressZero L A (a A (p i)) * pressZero L B (a B (p i)) ≤
      C.objective L U t (a U t)) ∧
    (∀ i : Slot k, i.val < n → ∀ t, 0 ≤ t → (7/5)*t ≤ p i →
    let A := pressChild L i false
    let B := pressChild L i true
    let U := pressBranch L i
    pressZero L U (a U t) ≤ pressR (pressReward t / p i) *
      pressZero L A (a A (p i)) * pressZero L B (a B (p i))) :=
  fork_optimality (root_attainment k) hc hn hp hpos hl a legal best

end
end Rigidity
