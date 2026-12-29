import Rigidity.ComparisonInputs
import Rigidity.FGKCounterexample
import Rigidity.HullCompact

/-! Variational statement in bridge.tex. The split labels follow chronology.
A price order is an independent permutation assigning each label its rank.
Time intervals of length zero and an initial stage with no split are allowed. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

abbrev Slot (k : ℕ) := Fin (k-1)
abbrev Prices (k : ℕ) := Slot k → ℝ

/-- Orient every cut towards the child not containing the inherited representative. -/
def canonicalRows (L : SplitRows k) : Prop :=
  ∀ i u, L.bit u i = true → ∀ j, j < i → L.bit u j = L.bit (L.left i) j

def splitAncestor (L : SplitRows k) (i j : Slot k) : Prop :=
  i < j ∧ ∀ u, u < i → L.bit (L.left i) u = L.bit (L.left j) u

def conePrices (L : SplitRows k) : Set (Prices k) :=
  {p | p ∈ probVectors (Slot k) ∧ ∀ i j, splitAncestor L i j → (7/5:ℝ)*p i ≤ p j}

def splitLaws (L : SplitRows k) (n : ℕ) : Set (BitColumn k → ℝ) :=
  {q | q ∈ probVectors (BitColumn k) ∧ ∀ x, liftBits x ∉ rowSpace L n → q x = 0}

def splitLetter (L : SplitRows k) (v : Slot k) (x : BitColumn k) :=
  liftBits x (L.right v) - liftBits x (L.left v)

def splitLater (L : SplitRows k) (n : ℕ) (π : Equiv.Perm (Slot k)) (v : Slot k)
    (x y : BitColumn k) : Prop :=
  ∀ i : Slot k, i.val < n → π v < π i → splitLetter L i x = splitLetter L i y

def splitGradient (L : SplitRows k) (n : ℕ) (π : Equiv.Perm (Slot k))
    (q : BitColumn k → ℝ) (v : Slot k) : ℝ :=
  if v.val < n then
    partitionEntropy q (fun x y => splitLetter L v x = splitLetter L v y ∧ splitLater L n π v x y)
      - partitionEntropy q (splitLater L n π v)
  else 0

def splitPressure (L : SplitRows k) (n : ℕ) (p : Prices k) : ℝ :=
  sSup {v | ∃ (π : Equiv.Perm (Slot k)) (q : BitColumn k → ℝ), q ∈ splitLaws L n ∧
    v = ∑ i, p i * splitGradient L n π q i}

def netPressure (L : SplitRows k) (n : ℕ) (p : Prices k) :=
  splitPressure L n p - ∑ i : Slot k, if i.val < n then p i else 0

def splitTime (w : Fin k → ℝ) (b : ℝ) (v : Slot k) :=
  b + ∑ i : Fin k, if v.val < i.val then w i else 0

def splitProgram (L : SplitRows k) (w : Fin k → ℝ) (b : ℝ) : Prop :=
  0 ≤ b ∧ b < 1 ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1-b ∧
  ∀ p ∈ conePrices L, ∑ v, p v * splitTime w b v ≤ ∑ i, w i * splitPressure L i.val p

def treeValue (L : SplitRows k) : ℝ :=
  sInf ((fun p => sSup (Set.range fun i : Fin k => netPressure L i.val p)) '' (conePrices L))

def treeEndpoint (L : SplitRows k) := treeValue L / (1 + treeValue L)

def strictSplitEndpoints (k : ℕ) : Set ℝ :=
  {b | ∃ (r : ℕ) (F : EntropyFlag k r) (L : SplitRows k), prefixRows L F.V ∧
    strictEntropy F b ∧ separatesRows (F.V (Fin.last r))}

def fixedMultiplicity (k : ℕ) : Prop :=
  beta k = sSup (strictSplitEndpoints k) ∧
  beta k = sSup {b | 0 < b ∧ ∃ (L : SplitRows k) (w : Fin k → ℝ), canonicalRows L ∧ splitProgram L w b} ∧
  IsGreatest (treeEndpoint '' {L : SplitRows k | canonicalRows L}) (beta k)

def pressureUpper (k : ℕ) : Prop :=
  ∀ (r : ℕ) (F : EntropyFlag k r) (b a : ℝ), chargedEntropy F b → separatesBy F a →
  ∃ (L : SplitRows k) (w : Fin k → ℝ), canonicalRows L ∧ splitProgram L w b ∧ ∀ v, a ≤ splitTime w b v

def pressureRecovery (k : ℕ) : Prop :=
  ∀ (L : SplitRows k) (w : Fin k → ℝ) (b u : ℝ), canonicalRows L → splitProgram L w b →
    0 < u → u < b → ∃ x ∈ strictSplitEndpoints k, u < x

def priceDelay (k : ℕ) : Prop :=
  ∀ (L : SplitRows k) (w : Fin k → ℝ) (a : ℝ), canonicalRows L → splitProgram L w 0 →
    0 < a → (∀ v, a ≤ splitTime w 0 v) →
    ∃ (M : SplitRows k) (z : Fin k → ℝ), canonicalRows M ∧ splitProgram M z (a/100)

end
end Rigidity
