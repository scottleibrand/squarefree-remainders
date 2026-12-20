import Mathlib.Data.Nat.Prime.Factorial
import Reciprocal
import Mathlib.Tactic.NormNum

/-! A certificate for the finite part of an Euler product, evaluated as one
integer comparison by the Lean kernel. No floating-point products or logs. -/
namespace ShiftGap.Window
open Finset

def accepted (q : ℕ) : Bool :=
  decide (2 < q) && (if q ≤ 90 then decide q.Prime else Nat.gcd q (Nat.factorial 90) == 1)

theorem accepts {q : ℕ} (hq : q.Prime) (big : 2 < q) : accepted q = true := by
  rw [accepted]
  split
  · simp [big,hq]
  next gt =>
    have h := hq.coprime_factorial_of_lt (lt_of_not_ge gt)
    simp [big,Nat.coprime_iff_gcd_eq_one.mp h]

def factor (z q : ℕ) := if accepted q then q^2 + z else 1

def tree (z : ℕ) : ℕ → ℕ → ℕ
  | 0, a => factor z (a+1)
  | k+1, a => tree z k a * tree z k (a+2^k)

theorem tree_eq (z k a : ℕ) : tree z k a =
    ∏ i ∈ range (2^k), factor z (a+i+1) := by
  induction k generalizing a with
  | zero => simp [tree]
  | succ k ih =>
    rw [tree,ih,ih,pow_succ,Nat.mul_two,prod_range_add]
    simp only [Nat.add_assoc]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem cert :
    Nat.factorial 185 * tree 320000 13 0 * 3^40 * 10^514 ≤
    (320000:ℕ)^185 * tree 0 13 0 := by decide +kernel

end ShiftGap.Window
