import EulerCert

/-! Compute a certified upper bound for the first part of
Σ 1/(p ord_p(2)). Only the first 127 powers need checking. -/
namespace ShiftGap.Orders
open Finset

def seek (q : ℕ) : ℕ → ℕ → ℕ
  | 0, d => d
  | k+1,d => if 2^d % q = 1 then d else seek q k (d+1)

lemma seek_le {q e : ℕ} (h : 2^e % q = 1) (k d : ℕ) (le : d ≤ e) :
    seek q k d ≤ e := by
  induction k generalizing d with
  | zero => exact le
  | succ k ih =>
    rw [seek]
    split
    · exact le
    next no => exact ih (d+1) (by
      have : d ≠ e := by rintro rfl;contradiction
      omega)

lemma seek_ge (q k d : ℕ) : d ≤ seek q k d := by
  induction k generalizing d with
  | zero => exact le_rfl
  | succ k ih =>
    rw [seek]
    split
    · exact le_rfl
    exact (Nat.le_succ d).trans (ih _)

def weight (q : ℕ) :=
  if Window.accepted q then 1000000000 / (q * seek q 127 1) + 1 else 0

def total : ℕ → ℕ → ℕ
  | 0,a => weight (a+1)
  | k+1,a => total k a + total k (a+2^k)

theorem sum_eq (k a : ℕ) : total k a = ∑ i ∈ range (2^k), weight (a+i+1) := by
  induction k generalizing a with
  | zero => simp [total]
  | succ k ih =>
    rw [total,ih,ih,pow_succ,Nat.mul_two,sum_range_add]
    simp only [Nat.add_assoc]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem checked : total 12 0 ≤ 320000000 := by decide +kernel

end ShiftGap.Orders
