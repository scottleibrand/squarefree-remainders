import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Basic

/-! Unconditional in the input. The two probabilities differ only in
their normalization. The first scales the error by the whole layer.
The second conditions on positivity and the local obstruction at 2. -/
namespace LayerStatement
open Finset Real
open scoped Classical
noncomputable section

def trials (H k n : ℕ) :=
  (powersetCard k (Ioc 0 H)).filter (fun S => (∑ e ∈ S, (2:ℕ)^e) < n)
def wins (H k n : ℕ) :=
  ((trials H k n).filter fun S => Squarefree (n - ∑ e ∈ S, (2:ℕ)^e)).card
def eligible (H k n : ℕ) :=
  ((trials H k n).filter fun S => ¬4 ∣ n - ∑ e ∈ S, (2:ℕ)^e).card

def shifted : Prop :=
  ∀ η : ℝ, 0 < η → ∃ J : ℕ, 0 < J ∧ ∀ H k n : ℕ,
    J ≤ H → H ≤ 9*k → 9*k ≤ 8*H → Odd n → n < 2^(H+1) →
    |(wins H k n:ℝ) - (8/π^2)*(trials H k n).card| ≤ η*H.choose k

def conditional : Prop :=
  ∀ η : ℝ, 0 < η → ∃ J : ℕ, 0 < J ∧ ∀ n k : ℕ, let H := Nat.log 2 n
    J ≤ H → H ≤ 9*k → 9*k ≤ 8*H →
    0 < eligible H k n ∧ |(wins H k n:ℝ) / eligible H k n - 8/π^2| ≤ η

def numerous : Prop :=
  ∃ J : ℕ, 0 < J ∧ ∀ n k : ℕ, let H := Nat.log 2 n
    J ≤ H → H ≤ 9*k → 9*k ≤ 8*H →
    0 < wins H k n ∧ (4/π^2)*eligible H k n ≤ (wins H k n:ℝ)

def conclusion := shifted ∧ conditional ∧ numerous
end
end LayerStatement
