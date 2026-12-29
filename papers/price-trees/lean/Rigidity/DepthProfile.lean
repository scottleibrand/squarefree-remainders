import Rigidity.DepthNumbers

/-! Exact normalized-time grid. v is written 1 followed by the last j bits.
All breakpoints, including the end of a parent's recent period, divide
the common clock. The right endpoint is included in every nonempty piece. -/
namespace Rigidity

def depthClock : ℕ := (treeDen * treeRatios.prod)^5

def sigmaNumer : ℕ := 174419120 ^ 5

def sigmaTick : ℕ := sigmaNumer * depthClock / treeDen^5

def wordTicks (a w : ℕ) : ℕ :=
  let j := w.log2
  let u := a*2^j + w%2^j
  treeDen^(5-j) * ((List.range j).map fun h => treeRatios.getD (u/2^h % 8) 0).prod

def ancestorWord (g j : ℕ) := 2^j + g%2^j
def ancestorType (g j : ℕ) := (g / 2^j) % 4

def blockLow (g j : ℕ) : ℕ :=
  sigmaNumer * depthClock / wordTicks (ancestorType g j) (ancestorWord g j)

def blockHigh (g j : ℕ) : ℕ :=
  if j == 4 then depthClock else min depthClock (blockLow g (j+1))

structure DepthPiece where
  lo : ℕ
  hi : ℕ
  credit : ℕ

def depthPiecesAt (g j : ℕ) : List DepthPiece :=
  let a := ancestorType g j
  let v := ancestorWord g j
  let rows := treeLaw.getD a []
  let bound (n : ℕ) := wordTicks a (rows.getD n (1,[])).1 * depthClock / wordTicks a v
  (List.range 31).filterMap fun i =>
    let lo := max (blockLow g j) (if i == 30 then 0 else bound (i+1))
    let hi := min (blockHigh g j) (bound i)
    if lo < hi then some ⟨lo,hi,blockCredit v (rows.take (i+1))⟩ else none

def depthPieces (g : ℕ) : List DepthPiece :=
  [4,3,2,1,0].flatMap (depthPiecesAt g)

def depthArea (x : DepthPiece) := (x.hi - x.lo) * x.credit

def depthOK : List DepthPiece → ℕ → ℕ → Bool
  | [], r, t => (r == sigmaTick) &&
      decide (100000001 * (depthClock * creditDen) < 100000000*t)
  | x::xs, r, t =>
    (x.hi == r) && decide (x.lo < x.hi) && decide (0 < x.credit) &&
    decide (20000 * (depthClock * creditDen) < 20000*t + 18249*x.hi*x.credit) &&
    decide (depthClock * creditDen < t + depthArea x + x.lo * creditDen) &&
    depthOK xs x.lo (t + depthArea x)

def suffixOK (g : ℕ) : Bool := depthOK (depthPieces g) depthClock 0

end Rigidity
