import Rigidity.ConvPlan

/-! A finite delay schedule. A cell records its original chronology
index and the subset of splits retained there after delays. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

abbrev SplitSet (k : ℕ) := Finset (Slot k)
abbrev DelayCell (k : ℕ) := Fin k × SplitSet k
abbrev DelayScores (k : ℕ) := Fin k → SplitSet k → Prices k

def initialSplits {k : ℕ} (i : Fin k) : SplitSet k := univ.filter (fun v => v.val < i.val)

def legalSplits (L : SplitRows k) (i : Fin k) (A : SplitSet k) : Prop :=
  A ⊆ initialSplits i ∧ ∀ v w, directSplit L v w → w ∈ A → v ∈ A

def splitBottom (L : SplitRows k) (v : Slot k) (A : SplitSet k) : Prop :=
  ∀ w ∈ A, ¬ directSplit L v w

def retainedScore (L : SplitRows k) (π : Equiv.Perm (Slot k))
    (q : BitColumn k → ℝ) (A : SplitSet k) (v : Slot k) : ℝ :=
  let after := fun x y => ∀ i ∈ A, π v < π i → splitLetter L i x = splitLetter L i y
  if v ∈ A then partitionEntropy q (fun x y => splitLetter L v x = splitLetter L v y ∧ after x y)
      - partitionEntropy q after else 0

def retainedMixture (L : SplitRows k) (p : Prices k) (i : Fin k) : Set (SplitSet k → Prices k) :=
  convexHull ℝ {h | ∃ (π : Equiv.Perm (Slot k)) (q : BitColumn k → ℝ),
    (∀ v w, p v < p w → π v < π w) ∧ q ∈ splitLaws L i.val ∧
    priceEval p (splitGradient L i.val π q) = splitPressure L i.val p ∧ h = retainedScore L π q}

def erasureLaws (L : SplitRows k) (h : DelayScores k) : Prop :=
  ∀ i A, legalSplits L i A → ∀ v ∈ A,
    (splitBottom L v A → 1 < h i A v ∧
      ∀ j ∈ A, j ≠ v → h i A j +
        (if directSplit L j v then (7/5)*(h i A v-1) else 0) ≤ h i (A.erase v) j) ∧
    (¬ splitBottom L v A → h i A v ≤ 1)

def delayValue (h : DelayScores k) (s : DelayCell k) (v : Slot k) :=
  if v ∈ s.2 then h s.1 s.2 v - 1 else 0

def delayWeights (L : SplitRows k) (w : Fin k → ℝ) (μ : DelayCell k → ℝ) : Prop :=
  (∀ s, 0 ≤ μ s) ∧ (∀ i, ∑ A, μ (i,A) = w i) ∧
  (∀ s, 0 < μ s → legalSplits L s.1 s.2) ∧
  ∀ s, 0 < μ s → ∀ t, 0 < μ t → s.2 ⊆ t.2 ∨ t.2 ⊆ s.2

def delayPays (μ : DelayCell k → ℝ) (h : DelayScores k) (u : ℝ) : Prop :=
  ∀ v, u < ∑ s, μ s * delayValue h s v ∧
    ∀ I : SplitSet k → Prop, (∀ A B, A ⊆ B → I B → I A) →
      (∃ s, 0 < μ s ∧ v ∈ s.2 ∧ I s.2) →
      0 < ∑ s, if I s.2 then μ s * delayValue h s v else 0

def delayedSchedule (L : SplitRows k) (w : Fin k → ℝ) (u : ℝ) : Prop :=
  ∃ p ∈ conePrices L, (∀ i, 0 < p i) ∧
    ∃ (h : DelayScores k) (μ : DelayCell k → ℝ), (∀ i, h i ∈ retainedMixture L p i) ∧
      delayWeights L w μ ∧ delayPays μ h u

def splitErasure (k : ℕ) : Prop :=
  ∀ (L : SplitRows k), canonicalRows L → ∀ (p : Prices k), p ∈ conePrices L → (∀ i, 0 < p i) →
  ∀ (g : Fin k → Prices k), (∀ i, g i ∈ convexHull ℝ (stageResponse L p i)) →
  ∃ h : DelayScores k, (∀ i, h i ∈ retainedMixture L p i) ∧
    (∀ i, h i (initialSplits i) = g i) ∧ erasureLaws L h

end
end Rigidity
