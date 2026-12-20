import TwinLine

/-! A product bound and a short divisor list for cubic intercepts. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

variable {x y : Point} {a b t u s : ℤ} {W : ℕ}

lemma cubic_size (hn : h ≠ 0) (bn : b ≠ 0) (td : 4*W ≤ D)
    (tw : t.natAbs ≤ W) (du : D ≤ u.natAbs) (ds : D^2*s.natAbs ≤ X)
    (e : t^3*s = h*b^2*(3*t-2*b*u)) :
    b.natAbs^3 * D^3 ≤ W^3*X := by
  have bb := Int.natAbs_pos.mpr bn
  have low := Nat.mul_le_mul_left b.natAbs du
  have up := Nat.le_mul_of_pos_left D bb
  have lt : b.natAbs*D ≤ (3*t-2*b*u).natAbs := by
    have r := Int.natAbs_sub_le (3*t) (3*t-2*b*u)
    rw [sub_sub_cancel,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,
      show (2:ℤ).natAbs = 2 by decide,show (3:ℤ).natAbs = 3 by decide,
      mul_assoc] at r
    omega
  have z := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_pow] at z
  have a := Nat.le_mul_of_pos_left (b.natAbs^2) (Int.natAbs_pos.mpr hn)
  calc
    _ = D^2*(b.natAbs^2*(b.natAbs*D)) := by ring
    _ ≤ D^2*(h.natAbs*b.natAbs^2*(3*t-2*b*u).natAbs) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul a lt)
    _ = t.natAbs^3*(D^2*s.natAbs) := by rw [← z]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left tw _) ds

lemma Link.cubic_product (q : Link D E R X W x y a b t) (hn : h ≠ 0)
    (l : t^3*x.s = h*b^2*(3*t-2*b*x.u)) (m : t^3*x.r = h*a^2*(a*x.v-3*b*x.u))
    (cost : W^6*X^2 ≤ Z^3*(D*E)^3) : (a*b).natAbs ≤ Z := by
  have wp := (Int.natAbs_pos.mpr q.tn).trans_le q.tw
  have dp := q.td
  have ep := q.te
  have z : (-t)^3*x.r = (-h)*a^2*(3*(-t)-2*a*x.v) := by
    linear_combination -m + 3*h*a^2*q.l
  have l1 := cubic_size hn q.bn dp q.tw q.rx.du q.rx.ds l
  have l2 := cubic_size (neg_ne_zero.mpr hn) q.an ep
    (by rw [Int.natAbs_neg];exact q.tw) q.rx.ev q.rx.er z
  have k : (a*b).natAbs^3*(D*E)^3 ≤ Z^3*(D*E)^3 := by
    apply le_trans _ cost
    rw [Int.natAbs_mul]
    convert Nat.mul_le_mul l1 l2 using 1 <;> ring
  have ge := Nat.le_of_mul_le_mul_right k (Nat.pow_pos (Nat.mul_pos
    (by omega : 0 < D) (by omega : 0 < E)))
  exact le_of_not_gt fun gt => ge.not_gt (Nat.pow_lt_pow_left gt (by decide))

end PairBound.Twins
