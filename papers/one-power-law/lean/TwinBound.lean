import TwinSmall

/-! Exact determinant bounds before removing column scale factors. -/
namespace PairBound.Twins
open Finset Matrix

lemma nat_bound {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℤ) (B : κ → ℕ)
    (small : ∀ i j, (A i j).natAbs ≤ B j) :
    A.det.natAbs ≤ (Fintype.card κ).factorial * ∏ j, B j := by
  have s (i j : κ) : |A i j| ≤ (B j:ℤ) := by
    rw [← Int.natCast_natAbs];exact_mod_cast small i j
  have h := ShortKernel.column_bound A (fun j => (B j:ℤ)) s
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

variable {R H X M : ℕ} {c : ℤ} {p : Point}

def cost4 (R X H M : ℕ) : Fin 4 → ℕ :=
  ![R*H*X,R*H*X,2*R^2*H*M^2,4*R^3*H*M*X]

def cost6 (R X H M : ℕ) : Fin 6 → ℕ :=
  ![(R*H)^2*X,(R*H)^2*X,(R*H)^2*X,R*(M*H)^2,2*R^2*H^2*M^2,4*R^3*H^2*M*X]

lemma Narrow.each4 (n : Narrow R X H M c p) (j : Fin 4) :
    (centered4 c p j).natAbs ≤ cost4 R X H M j := by
  fin_cases j
  · simpa [centered4,cost4,Int.natAbs_mul] using Nat.mul_le_mul n.vq n.sx
  · simpa [centered4,cost4,Int.natAbs_mul] using Nat.mul_le_mul n.delta_bound n.sx
  · exact n.fourA
  exact n.fourB

lemma Narrow.each6 (n : Narrow R X H M c p) (j : Fin 6) :
    (centered6 c p j).natAbs ≤ cost6 R X H M j := by
  fin_cases j
  · simpa [centered6,cost6,Int.natAbs_mul,Int.natAbs_pow] using Nat.mul_le_mul (Nat.pow_le_pow_left n.vq 2) n.sx
  · simpa [centered6,cost6,sq,Int.natAbs_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul n.delta_bound n.vq) n.sx
  · simpa [centered6,cost6,Int.natAbs_mul,Int.natAbs_pow] using Nat.mul_le_mul (Nat.pow_le_pow_left n.delta_bound 2) n.sx
  · exact n.error
  · exact n.sixA
  exact n.sixB

theorem centered_bound4 (q : Fin 4 → Point) (small : ∀ i, Narrow R X H M c (q i)) :
    (Matrix.of (fun i => centered4 c (q i))).det.natAbs ≤ 192*R^7*H^4*M^3*X^3 := by
  apply (nat_bound _ (cost4 R X H M) (fun i => (small i).each4)).trans_eq
  simp [cost4,Fin.prod_univ_succ,Nat.factorial]
  ring

theorem centered_bound6 (q : Fin 6 → Point) (small : ∀ i, Narrow R X H M c (q i)) :
    (Matrix.of (fun i => centered6 c (q i))).det.natAbs ≤ 5760*R^12*H^12*M^5*X^4 := by
  apply (nat_bound _ (cost6 R X H M) (fun i => (small i).each6)).trans_eq
  simp [cost6,Fin.prod_univ_succ,Nat.factorial]
  ring

end PairBound.Twins
