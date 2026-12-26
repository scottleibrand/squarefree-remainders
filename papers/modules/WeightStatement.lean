import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! A consequence about ordinary integers. Leading zeroes are allowed.
No reference to the model, shifts or representations is needed. -/
namespace WeightStatement
open Real Finset
open scoped Classical
noncomputable section

def weight (x : ℕ) := (Nat.digits 2 x).sum
def words (L k : ℕ) := (range (2^L)).filter (fun x => weight x = k)
def successes (L k : ℕ) := ((words L k).filter Squarefree).card
def possible (L k : ℕ) := ((words L k).filter fun x => ¬4 ∣ x).card

def exactCounts : Prop :=
  ∀ L k : ℕ, (words L k).card = L.choose k ∧
    (2 ≤ L → possible L k = L.choose k - (L-2).choose k)

def finitePrediction : Prop :=
  ∀ η : ℝ, 0 < η → ∃ J : ℕ, 0 < J ∧ ∀ L k : ℕ,
    J ≤ L → L ≤ 9*k → 9*k ≤ 8*L →
    0 < possible L k ∧ |(successes L k:ℝ) / possible L k - 8/π^2| ≤ η

def parabola : Prop :=
  ∀ η : ℝ, 0 < η → ∃ J : ℕ, 0 < J ∧ ∀ L k : ℕ,
    J ≤ L → L ≤ 9*k → 9*k ≤ 8*L →
    let t := (k:ℝ) / L
    |(successes L k:ℝ)/ (L.choose k) - (8/π^2)*(2*t - t^2)| ≤ η

def conclusion : Prop := exactCounts ∧ finitePrediction ∧ parabola
end
end WeightStatement
