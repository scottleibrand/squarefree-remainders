import Rigidity.DepthProfile
import Rigidity.CutTree

namespace Rigidity
open Real
noncomputable section

def tick (n : ℕ) : ℝ := (n : ℝ) / depthClock
def reward (n : ℕ) : ℝ := (n : ℝ) / creditDen
def volume (n : ℕ) : ℝ := (n : ℝ) / ((depthClock:ℝ) * creditDen)

/-- Cumulative area above z and the value at z. At a boundary the
lower interval owns the point. Below sigma the value is zero. -/
def depthRead (z : ℝ) : List DepthPiece → ℝ × ℝ
  | [] => (0,0)
  | x::xs =>
    if tick x.lo < z then ((tick x.hi-z)*reward x.credit, reward x.credit)
    else ((tick x.hi-tick x.lo)*reward x.credit + (depthRead z xs).1,(depthRead z xs).2)

/-- Lower credit from s down to t, freezing the value at B below that cutoff. -/
def frozenArea (g : ℕ) (s B t : ℝ) : ℝ :=
  let r := depthRead (max B t / s) (depthPieces g)
  s*r.1 + (max B t - t)*r.2

end
end Rigidity
