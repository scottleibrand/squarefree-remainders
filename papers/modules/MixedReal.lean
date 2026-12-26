import TwinZero

/-! At the real place the offset is allowed to have size G R.
G is recovered as divisibility at the other place. -/
namespace PairBound.Mixed
open Twins

structure Narrow (G R X H M : ℕ) (c : ℤ) (p : Point) : Prop where
  rp : 0 < R
  hp : 0 < H
  low : G*M ≤ X
  high : X ≤ G*M^2
  vp : H ≤ p.v.natAbs
  vq : p.v.natAbs ≤ R*H
  sx : p.s.natAbs ≤ X
  close : (delta c p).natAbs ≤ p.v.natAbs
  l : c.natAbs ≤ M*R
  error : (err p).natAbs ≤ R*((M*H)^2*G)

variable {G R H X M : ℕ} {c : ℤ} {p : Point}

lemma Narrow.delta_bound (n : Narrow G R X H M c p) :
    (delta c p).natAbs ≤ R*H := n.close.trans n.vq

lemma Narrow.rest_bound (n : Narrow G R X H M c p) :
    (rest c p).natAbs ≤ 2*R^2*H^2*M^2*G := by
  have rp := n.rp
  apply (Int.natAbs_add_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_pow]
  apply (Nat.add_le_add n.error (Nat.mul_le_mul
    (Nat.pow_le_pow_left n.delta_bound 2) (n.sx.trans n.high))).trans
  apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_self_pow
    (by decide : 2 ≠ 0) R)) _).trans
  exact le_of_eq (by ring)

lemma Narrow.last_bound (n : Narrow G R X H M c p) :
    (last c p).natAbs ≤ 4*R^3*H^2*M*X := by
  have rp := n.rp
  apply (Int.natAbs_add_le ..).trans
  simp only [Int.natAbs_mul,show (2:ℤ).natAbs = 2 by decide]
  have l : 2*R^2*H^2*M^2*G ≤ 2*R^3*H^2*(M*X) :=
    calc
      _ = 2*R^2*H^2*(M*(G*M)) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right rp (by decide)))) (Nat.mul_le_mul_left _ n.low)
  apply (Nat.add_le_add (n.rest_bound.trans l) (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ n.l)
      n.delta_bound) n.vq) n.sx)).trans
  exact le_of_eq (by ring)

lemma Narrow.fourA (n : Narrow G R X H M c p) :
    (centered4 c p 2).natAbs ≤ 2*R^2*H*M^2*G := by
  apply Nat.le_of_mul_le_mul_left _ n.hp
  apply (Nat.mul_le_mul_right _ n.vp).trans
  rw [← Int.natAbs_mul,id4a]
  exact n.rest_bound.trans_eq (by ring)

lemma Narrow.fourB (n : Narrow G R X H M c p) :
    (centered4 c p 3).natAbs ≤ 4*R^3*H*M*X := by
  apply Nat.le_of_mul_le_mul_left _ n.hp
  apply (Nat.mul_le_mul_right _ n.vp).trans
  apply Nat.le_of_mul_le_mul_left _ (n.hp.trans_le n.vp)
  rw [← mul_assoc,← sq,← Int.natAbs_pow,← Int.natAbs_mul,id4b,Int.natAbs_mul]
  exact Nat.mul_le_mul n.close (n.last_bound.trans_eq (by ring))

lemma Narrow.sixA (n : Narrow G R X H M c p) :
    (centered6 c p 4).natAbs ≤ 2*R^2*H^2*M^2*G := by
  apply Nat.le_of_mul_le_mul_left _ (n.hp.trans_le n.vp)
  rw [← Int.natAbs_mul,id6a,Int.natAbs_mul]
  exact Nat.mul_le_mul n.close n.rest_bound

lemma Narrow.sixB (n : Narrow G R X H M c p) :
    (centered6 c p 5).natAbs ≤ 4*R^3*H^2*M*X := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n.hp.trans_le n.vp) (n:=2))
  rw [← Int.natAbs_pow,← Int.natAbs_mul,id6b,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left n.close 2) n.last_bound

open Finset Matrix

def cost4 (G R X H M : ℕ) : Fin 4 → ℕ :=
  ![R*H*X,R*H*X,2*R^2*H*M^2*G,4*R^3*H*M*X]

def cost6 (G R X H M : ℕ) : Fin 6 → ℕ :=
  ![(R*H)^2*X,(R*H)^2*X,(R*H)^2*X,R*((M*H)^2*G),2*R^2*H^2*M^2*G,4*R^3*H^2*M*X]

lemma Narrow.each4 (n : Narrow G R X H M c p) (j : Fin 4) :
    (centered4 c p j).natAbs ≤ cost4 G R X H M j := by
  fin_cases j
  · simpa [centered4,cost4,Int.natAbs_mul] using Nat.mul_le_mul n.vq n.sx
  · simpa [centered4,cost4,Int.natAbs_mul] using Nat.mul_le_mul n.delta_bound n.sx
  · exact n.fourA
  exact n.fourB

lemma Narrow.each6 (n : Narrow G R X H M c p) (j : Fin 6) :
    (centered6 c p j).natAbs ≤ cost6 G R X H M j := by
  fin_cases j
  · simpa [centered6,cost6,Int.natAbs_mul,Int.natAbs_pow] using Nat.mul_le_mul (Nat.pow_le_pow_left n.vq 2) n.sx
  · simpa [centered6,cost6,sq,Int.natAbs_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul n.delta_bound n.vq) n.sx
  · simpa [centered6,cost6,Int.natAbs_mul,Int.natAbs_pow] using Nat.mul_le_mul (Nat.pow_le_pow_left n.delta_bound 2) n.sx
  · exact n.error
  · exact n.sixA
  exact n.sixB

theorem centered_bound4 (q : Fin 4 → Point) (small : ∀ i, Narrow G R X H M c (q i)) :
    (Matrix.of (fun i => centered4 c (q i))).det.natAbs ≤ 192*R^7*H^4*M^3*X^3*G := by
  apply (nat_bound _ (cost4 G R X H M) (fun i => (small i).each4)).trans_eq
  simp [cost4,Fin.prod_univ_succ,Nat.factorial]
  ring

theorem centered_bound6 (q : Fin 6 → Point) (small : ∀ i, Narrow G R X H M c (q i)) :
    (Matrix.of (fun i => centered6 c (q i))).det.natAbs ≤ 5760*R^12*H^12*M^5*X^4*G^2 := by
  apply (nat_bound _ (cost6 G R X H M) (fun i => (small i).each6)).trans_eq
  simp [cost6,Fin.prod_univ_succ,Nat.factorial]
  ring

end PairBound.Mixed
