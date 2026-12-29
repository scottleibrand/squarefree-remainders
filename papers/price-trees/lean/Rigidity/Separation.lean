import Rigidity.FGK
import Rigidity.Entropy
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Flag statements for branching.tex (criterion), strict-transfer.tex and
separation-transfer.tex (s-weak). There are r+1 positive-length stages,
indexed from zero. All quotient spaces are represented by their inverse
images in ℚ^k. The implicit initial V and W are the diagonal line. -/
namespace Rigidity
open Finset Filter Real Module
open scoped Classical Topology
noncomputable section

abbrev RowSpace (k : ℕ) := Submodule ℚ (Fin k → ℚ)
abbrev BitColumn (k : ℕ) := Fin k → Bool

def diagonalLine (k : ℕ) : RowSpace k :=
  Submodule.span ℚ {fun _ : Fin k => (1 : ℚ)}

def liftBits {k : ℕ} (x : BitColumn k) : Fin k → ℚ :=
  fun i => if x i then 1 else 0

def separatesRows {k : ℕ} (V : RowSpace k) : Prop :=
  ∀ i j : Fin k, i ≠ j → ∃ v ∈ V, v i ≠ v j

/-- A law on the whole cube, zero off the appropriate section.
Splitting the mass of a quotient point between its lifts is harmless:
every W tested below contains the diagonal. -/
structure EntropyFlag (k r : ℕ) where
  V : Fin (r+1) → RowSpace k
  aboveDiagonal : ∀ i, diagonalLine k < V i
  growing : StrictMono V
  generated : ∀ i, Submodule.span ℚ (Set.range (@liftBits k) ∩ (V i : Set (Fin k → ℚ))) = V i
  time : Fin (r+1) → ℝ
  timeRange : ∀ i, time i ∈ Set.Ioc (0 : ℝ) 1
  descending : StrictAnti time
  law : Fin (r+1) → BitColumn k → ℝ
  nonneg : ∀ i x, 0 ≤ law i x
  total : ∀ i, ∑ x, law i x = 1
  supported : ∀ i x, liftBits x ∉ V i → law i x = 0

variable {k r : ℕ} (F : EntropyFlag k r) (W : Fin (r+1) → RowSpace k)

/-- Tests range over all nested rational subspaces, including equal
successive entries. No cube generation condition is imposed on W. -/
def subflagTest : Prop :=
  Monotone W ∧ ∀ i, diagonalLine k ≤ W i ∧ W i ≤ F.V i

def rankCost (i : Fin (r+1)) : ℝ :=
  ((finrank ℚ (F.V i) - finrank ℚ (W i) : ℕ) : ℝ)

def cosetEntropy (i : Fin (r+1)) : ℝ :=
  partitionEntropy (F.law i) (fun x y => liftBits x - liftBits y ∈ W i)

/-- The literal projected alphabet D and the pushforward of a lifted law.
Its zero class receives the masses of both constant columns. -/
def projectedBits {k : ℕ} (x : BitColumn k) :=
  (diagonalLine k).mkQ (liftBits x)

def finitePush {X Y : Type*} [Fintype X] (q : X → Y) (p : X → ℝ) (y : Y) : ℝ :=
  ∑ x with q x = y, p x

def projectedEntropy (i : Fin (r+1)) : ℝ :=
  partitionEntropy (finitePush (Set.rangeFactorization (@projectedBits k)) (F.law i))
    (fun x y => x.val - y.val ∈ (W i).map (diagonalLine k).mkQ)

def stageLength (b : ℝ) (i : Fin (r+1)) : ℝ :=
  F.time i - (if h : i.val < r then F.time ⟨i.val+1, Nat.succ_lt_succ h⟩ else b)

def entropySurplus (b : ℝ) : ℝ :=
  ∑ i, stageLength F b i * (cosetEntropy F W i - rankCost F W i)

/-- The first time may be 1 in the extension of the strict criterion. -/
def strictEntropy (b : ℝ) : Prop :=
  0 < b ∧ b < F.time (Fin.last r) ∧
  ∀ W, subflagTest F W → (∃ i, 0 < rankCost F W i) →
    b * rankCost F W (Fin.last r) < entropySurplus F W b

def fullStrictEntropy (b : ℝ) : Prop :=
  strictEntropy F b ∧ F.time 0 < 1 ∧ F.V (Fin.last r) = ⊤

def separatingStrictEntropy (b : ℝ) : Prop :=
  strictEntropy F b ∧ separatesRows (F.V (Fin.last r))

def weakEntropy : Prop :=
  ∀ W, subflagTest F W → 0 ≤ entropySurplus F W 0

def separatesBy (a : ℝ) : Prop :=
  ∃ i, a ≤ F.time i ∧ separatesRows (F.V i)

def separationTimes (k : ℕ) : Set ℝ :=
  insert 0 {a | 0 < a ∧ ∃ (r : ℕ) (F : EntropyFlag k r), weakEntropy F ∧ separatesBy F a}

def separationThreshold (k : ℕ) : ℝ := sSup (separationTimes k)

/-- The three inputs below are separate open obligations. -/
def strictFlagTransfer (k : ℕ) : Prop :=
  2 ≤ k ∧
  ∀ (r : ℕ) (F : EntropyFlag k r) (b : ℝ), separatingStrictEntropy F b →
    fgkGood k b

/-- Construction up to an arbitrarily small loss, as needed after rescaling. -/
def flagConversion (k : ℕ) (C : ℝ) : Prop :=
  2 ≤ k ∧ 0 < C ∧
  ∀ (r : ℕ) (F : EntropyFlag k r) (a : ℝ), weakEntropy F → separatesBy F a →
    ∀ u : ℝ, 0 < u → u < a / C →
      ∃ (m : ℕ) (G : EntropyFlag k m) (b : ℝ), u < b ∧ separatingStrictEntropy G b

/-- A consequence needed from the separated-event estimate, in the
integer model. The high cut is D^a. This formulation already requires
the passage from bins and Poisson counts to independent occupation. -/
def separatedEvent (k : ℕ) (a δ D : ℝ) (A : Finset ℕ) : Prop :=
  ∃ L : Finset (Finset ℕ), k ≤ L.card ∧ (∀ U ∈ L, U ⊆ A) ∧
    Set.InjOn (fun U : Finset ℕ => U.filter fun i : ℕ => D ^ a ≤ (i : ℝ)) (L : Set (Finset ℕ)) ∧
    ∀ U ∈ L, ∀ V ∈ L, (∑ i ∈ U, (i : ℝ)) ≤ (∑ i ∈ V, (i : ℝ)) + 2 * D ^ δ

def separatedDecay (k : ℕ) : Prop :=
  2 ≤ k ∧
  ∀ a : ℝ, separationThreshold k < a → a < 1 → ∃ δ : ℝ, 0 < δ ∧
    Tendsto (fun D : ℝ => logProb D (separatedEvent k a δ D)) atTop (𝓝 0)

def separationComparison : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
    beta k ≤ separationThreshold k ∧ separationThreshold k ≤ C * beta k

def sharpFactor : ℝ :=
  (log 3 + log (3 / 2) / log (2 / (exp 1 - 1))) / (1 - log (7 / 3))

/-- The maximum formulation excludes empty sets, unbounded ranges and
degenerate denominators. Uniqueness is the extra assertion of sharp.tex. -/
def sharpSeparation : Prop :=
  (∀ k : ℕ, 2 ≤ k → 0 < beta k) ∧
  IsGreatest {x : ℝ | ∃ k : ℕ, 2 ≤ k ∧ x = separationThreshold k / beta k} sharpFactor ∧
  ∀ k : ℕ, 2 ≤ k → (separationThreshold k / beta k = sharpFactor ↔ k = 3)

end
end Rigidity
