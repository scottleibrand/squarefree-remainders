import TwinRows

/-! Column estimates after integral centering. The last column is
allowed to retain its cubic term. -/
namespace PairBound.Twins

structure Narrow (R X H M : ℕ) (c : ℤ) (p : Point) : Prop where
  rp : 0 < R
  hp : 0 < H
  low : M ≤ X
  high : X ≤ M^2
  vp : H ≤ p.v.natAbs
  vq : p.v.natAbs ≤ R*H
  sx : p.s.natAbs ≤ X
  close : (delta c p).natAbs ≤ p.v.natAbs
  l : c.natAbs ≤ M*R
  error : (err p).natAbs ≤ R*(M*H)^2

def rest (c : ℤ) (p : Point) := err p + delta c p^2*p.s
def last (c : ℤ) (p : Point) := rest c p + 2*c*delta c p*p.v*p.s

lemma id4a (c : ℤ) (p : Point) : p.v * centered4 c p 2 = rest c p := by
  simp [centered4,rest,err,delta]; ring

lemma id4b (c : ℤ) (p : Point) : p.v^2 * centered4 c p 3 = delta c p * last c p := by
  simp [centered4,last,rest,err,delta]; ring

lemma id6a (c : ℤ) (p : Point) : p.v * centered6 c p 4 = delta c p * rest c p := by
  simp [centered6,rest,err,delta]; ring

lemma id6b (c : ℤ) (p : Point) : p.v^2 * centered6 c p 5 = delta c p^2 * last c p := by
  simp [centered6,last,rest,err,delta]; ring

variable {R H X M : ℕ} {c : ℤ} {p : Point}

lemma Narrow.delta_bound (n : Narrow R X H M c p) :
    (delta c p).natAbs ≤ R*H := n.close.trans n.vq

lemma Narrow.rest_bound (n : Narrow R X H M c p) :
    (rest c p).natAbs ≤ 2*R^2*H^2*M^2 := by
  have rp := n.rp
  apply (Int.natAbs_add_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_pow]
  apply (Nat.add_le_add n.error (Nat.mul_le_mul
    (Nat.pow_le_pow_left n.delta_bound 2) (n.sx.trans n.high))).trans
  apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_self_pow
    (by decide : 2 ≠ 0) R)) _).trans
  exact le_of_eq (by ring)

lemma Narrow.last_bound (n : Narrow R X H M c p) :
    (last c p).natAbs ≤ 4*R^3*H^2*M*X := by
  have rp := n.rp
  apply (Int.natAbs_add_le ..).trans
  simp only [Int.natAbs_mul,show (2:ℤ).natAbs = 2 by decide]
  have l : 2*R^2*H^2*M^2 ≤ 2*R^3*H^2*(M*X) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right rp (by decide)))) (by rw [sq];exact Nat.mul_le_mul_left _ n.low)
  apply (Nat.add_le_add (n.rest_bound.trans l) (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ n.l)
      n.delta_bound) n.vq) n.sx)).trans
  exact le_of_eq (by ring)

lemma Narrow.fourA (n : Narrow R X H M c p) :
    (centered4 c p 2).natAbs ≤ 2*R^2*H*M^2 := by
  apply Nat.le_of_mul_le_mul_left _ n.hp
  apply (Nat.mul_le_mul_right _ n.vp).trans
  rw [← Int.natAbs_mul,id4a]
  exact n.rest_bound.trans_eq (by ring)

lemma Narrow.fourB (n : Narrow R X H M c p) :
    (centered4 c p 3).natAbs ≤ 4*R^3*H*M*X := by
  apply Nat.le_of_mul_le_mul_left _ n.hp
  apply (Nat.mul_le_mul_right _ n.vp).trans
  apply Nat.le_of_mul_le_mul_left _ (n.hp.trans_le n.vp)
  rw [← mul_assoc,← sq,← Int.natAbs_pow,← Int.natAbs_mul,id4b,Int.natAbs_mul]
  exact Nat.mul_le_mul n.close (n.last_bound.trans_eq (by ring))

lemma Narrow.sixA (n : Narrow R X H M c p) :
    (centered6 c p 4).natAbs ≤ 2*R^2*H^2*M^2 := by
  apply Nat.le_of_mul_le_mul_left _ (n.hp.trans_le n.vp)
  rw [← Int.natAbs_mul,id6a,Int.natAbs_mul]
  exact Nat.mul_le_mul n.close n.rest_bound

lemma Narrow.sixB (n : Narrow R X H M c p) :
    (centered6 c p 5).natAbs ≤ 4*R^3*H^2*M*X := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n.hp.trans_le n.vp) (n:=2))
  rw [← Int.natAbs_pow,← Int.natAbs_mul,id6b,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left n.close 2) n.last_bound

end PairBound.Twins
