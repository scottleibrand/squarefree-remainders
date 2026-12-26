import RangeStatement
import Mathlib.Data.Nat.Find

/-! A finite predictor whose lower and upper buffers are both absolute.
After reduction to an odd input, use an ordinary periodic model in
the lower half. In the upper half retain only the two largest omissions
and average a reflected periodic model over the feasible pairs. -/
namespace TerminalStatement
open Finset PowerStatement JointStatement LayerStatement Representation
open scoped Classical
noncomputable section

def product (B : ℕ) :=
  ∏ p ∈ (Ioc 2 B).filter Nat.Prime, p^2

/-- An odd representative of minus y for odd y. -/
def opposite (B y : ℕ) := 2 * product B * (y+1) - y

/-- The positions available for smaller omissions are exactly 1 to run. -/
def run (h : ℕ) (s : Finset ℕ) :=
  Nat.findGreatest (fun a => Ioc 0 a ⊆ s) h

def ends (h n : ℕ) := trials h (h-2) n

def weight (h j : ℕ) (s : Finset ℕ) : ℝ := (run h s).choose j

def mass (h j n : ℕ) : ℝ :=
  ∑ s ∈ ends h n, weight h j s

def reverse (B T h j n : ℕ) : ℝ :=
  (∑ s ∈ ends h n,
    model B T j (opposite B (n - ∑ e ∈ s, (2:ℕ)^e)) * weight h j s) / mass h j n

def oddEstimate (B T k n : ℕ) : ℝ :=
  let h := H n
  if 2*k ≤ h then model B T k n else reverse B T h (h-k-2) n

def estimate (B T k n : ℕ) := oddEstimate B T (d k n) (base n)

def fail (D₀ K : ℕ) (η : ℝ) (n : ℕ) :=
  ∃ B ≥ D₀, ∃ T, cycle B T ∧ ∃ k ≥ K, k+K ≤ H n ∧
    (D k n = 0 ∨ η < |fraction k n - estimate B T k n|)

def accuracy : Prop :=
  ∃ K : ℕ, 2 < K ∧ ∀ η : ℝ, 0 < η → ∃ D₀ : ℕ, few (fail D₀ K η)

/-- The exceptional set may depend on accuracy, but is shared across
all larger cutoffs, compatible periods and allowed counts. -/
def conclusion : Prop :=
  (∀ h j n : ℕ, 2^h ≤ n → j+2 ≤ h → 0 < mass h j n) ∧
  (∀ B : ℕ, ∃ T, cycle B T) ∧ accuracy

end
end TerminalStatement
