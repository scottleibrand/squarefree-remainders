import EdgeStatement

/-! Averages over the odd integers of a complete binary height.
Index i starts at the all-ones number and moves down by twos. -/
namespace DyadicStatement
open Finset Real PowerStatement JointStatement ScreenStatement
noncomputable section

def input (h i : ℕ) := 2^(h+2)-(2*i+1)
def block (h : ℕ) (f : ℕ → ℝ) :=
  (∑ i ∈ range (2^h), f (input h i)) / (2:ℝ)^h

/-- Unlike a pointwise assertion, this covers even k=1 and k=H-1. -/
def averageTail : Prop :=
  ∀ h k B : ℕ, k ≤ h → 0 < B →
    block h (sampleRate (hitAbove B) k) ≤ 5 / (B:ℝ) ∧
    block h (fun n => |fraction k n - truncated B k n|) ≤ 5 / (B:ℝ)

end
end DyadicStatement
