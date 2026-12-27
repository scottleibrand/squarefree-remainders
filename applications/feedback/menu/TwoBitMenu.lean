import Std

/- Finite arithmetic in README.md.  No prime tail hypothesis is
   hidden in these tests.  The reduction to the six rows and the interval
   for tau need separate proofs.  Only natural numbers occur below. -/
namespace TwoBitMenu
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

-- If a square hit the first time, keeping that residue is fatal.
-- Otherwise count the available digits giving success on the second try.
def localCount (q : Nat) (hit keep : Bool) : Nat :=
  if hit then (if keep then 0 else 1)
  else (if keep then q-1 else q-2)

-- Bits in s indicate first hits at squares 9, 25, 49, in that order.
def count (g s : Nat) : Nat :=
  localCount 9 (s.testBit 0) (g % 6 == 0) *
  localCount 25 (s.testBit 1) (g % 20 == 0) *
  localCount 49 (s.testBit 2) (g % 21 == 0)

def gaps : List Nat := [1,6,20,21,42,60]
def menus (m : Nat) : List Nat :=
  ((gaps.zipIdx 0).filter (fun x => m.testBit x.2)).map (fun x => x.1)
def best (m s : Nat) : Nat :=
  (menus m).foldl (fun a g => max a (count g s)) 0
def total (m : Nat) : Nat :=
  ((List.range 8).map (best m)).sum

def representative (g : Nat) : Nat :=
  if g % 20 == 0 then (if g % 6 == 0 then 60 else 20)
  else if g % 21 == 0 then (if g % 6 == 0 then 42 else 21)
  else if g % 6 == 0 then 6 else 1

def rowCheck (g : Nat) : Bool :=
  gaps.contains (representative g) &&
  (List.range 8).all (fun s => count g s == count (representative g) s)

theorem representatives : ((List.range 63).map Nat.succ).all rowCheck = true := by
  decide +kernel

-- The four replies are the entries 0, 2, 4, 5 of gaps.
def winner : Nat := 53
def policy (s : Nat) : Nat :=
  if !(s.testBit 0) && !(s.testBit 1) then 60
  else if !(s.testBit 0) && !(s.testBit 2) then 42
  else if !(s.testBit 1) then 20 else 1

theorem subtotals :
    total 1 = 9216 ∧ best 1 0 = 7567 ∧
    total winner = 10807 ∧ best winner 0 = 9024 ∧
    total 63 = 10809 ∧ best 63 0 = 9024 := by
  decide +kernel

theorem replies : menus winner = [1,20,42,60] ∧
    (List.range 8).all (fun s => (menus winner).contains (policy s) &&
      (count (policy s) s == best winner s)) = true := by
  decide +kernel

def qprod : Nat := 8 * 24 * 48
def tprod : Nat := 7 * 23 * 47
def scale : Nat := 10^15
def lo : Nat := 796066951638071
def hi : Nat := 796069084105439
def intercept (m : Nat) : Nat := scale * tprod * total m
def slope (m : Nat) : Nat := qprod * best m 0
def reward (t m : Nat) : Nat := intercept m - t * slope m

def endpoint (t m : Nat) : Bool :=
  decide (t * slope m ≤ intercept m) &&
  (decide (4 < (menus m).length) || (m == winner) ||
    decide (reward t m < reward t winner))
def test (m : Nat) : Bool := endpoint lo m && endpoint hi m

theorem extremal : (List.range 64).all test = true := by
  decide +kernel

def share (t : Nat) : Bool :=
  let x := reward t winner - reward t 1
  let y := reward t 63 - reward t 1
  decide (reward t 1 < reward t winner) &&
    decide (988911 * y < 1000000 * x) &&
    decide (1000000 * x < 988912 * y)

theorem shareBounds : share lo = true ∧ share hi = true := by
  decide +kernel

end TwoBitMenu

#print axioms TwoBitMenu.representatives
#print axioms TwoBitMenu.subtotals
#print axioms TwoBitMenu.replies
#print axioms TwoBitMenu.extremal
#print axioms TwoBitMenu.shareBounds
