import Rigidity.LogCertificate
import Rigidity.TreeTable

/-! Reverse block marginals. C(u) counts histories with no fixed representative
below u. Only the ancestors of the currently merged pair need an update. -/
namespace Rigidity

def fastTerms (x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fastTerms x y n + atanhFloor x y n

def logFloor (n : ℕ) : ℕ :=
  let k := n.log2
  k * fastTerms 1 3 20 + fastTerms (n-2^k) (n+2^k) 20

def logCeil (n : ℕ) : ℕ := logFloor n + (n.log2+1)*21

def entropyUnits : ℕ := 10^16 * treeDen

def triLower (p : ℕ) : ℕ :=
  if p == 0 then 0 else
    (p * logFloor treeDen + (treeDen-p) * logFloor (2*treeDen)) -
      (p * logCeil p + (treeDen-p) * logCeil (treeDen-p))

def coinLower : ℕ := treeDen * fastTerms 1 3 20

def massDen : ℕ := treeDen^31

def creditDen : ℕ := massDen * entropyUnits

abbrev BlockRows := List (ℕ × List ℕ)

/-- The parent of 1 is a sentinel of mass zero. -/
def clearPart (f : ℕ → ℕ) (u : ℕ) := f u - f (u/2)

def mergeSum (f : ℕ → ℕ) (pay : ℕ → ℕ → ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | u, p :: ps => clearPart f u * pay u p + mergeSum f pay (u/2) ps

def capUpdate (f : ℕ → ℕ) (w : ℕ) (ps : List ℕ) (q : ℕ) : ℕ :=
  if 0 < q ∧ treeBelow q w then
    mergeSum f (fun u p => if treeBelow u q then p else 0) w ps / treeDen
  else f q

def capacities : BlockRows → ℕ → ℕ
  | [], q => if q == 0 then 0 else massDen
  | (w,ps) :: rs, q => capUpdate (capacities rs) w ps q

def rowCredit (f : ℕ → ℕ) (w : ℕ) (ps : List ℕ) : ℕ :=
  (f (2*w) + f (2*w+1) - 2*f w) * coinLower +
    mergeSum f (fun _ p => triLower p) w ps

def blockCredit (v : ℕ) : BlockRows → ℕ
  | [] => 0
  | (w,ps) :: rs =>
    if v == w then rowCredit (capacities rs) w ps else blockCredit v rs

end Rigidity
