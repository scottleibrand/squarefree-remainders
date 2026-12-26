import MixedSize

/-! The two cubic brackets are (z−3w) and (w−3z). Eliminate w
if the first one is small relative to z. -/
namespace PairBound.Mixed
open Twins

variable {D E R X W N g Z H A B : ℕ} {x y : Point} {a b t k u h z w : ℤ}

lemma cubic_trap (rp : 16 ≤ R) (lo : B ≤ z.natAbs) (hi : w.natAbs ≤ R*A)
    (l : B^2*(z-3*w).natAbs ≤ H) (r : A^2*(w-3*z).natAbs ≤ H) :
    B^3 ≤ R^11*H := by
  have one : B*1 ≤ (z-3*w).natAbs + 4*R^2*(A*1) := by
    simp only [mul_one]
    apply lo.trans
    have p := Int.natAbs_add_le (z-3*w) (3*w)
    rw [sub_add_cancel,Int.natAbs_mul,show (3:ℤ).natAbs = 3 by decide] at p
    apply p.trans
    rw [mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul (by decide)
      (hi.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) R)))) _
  have two : B*1 ≤ 4*R*((z-3*w).natAbs+(w-3*z).natAbs) := by
    have r' := Int.natAbs_add_le (z-3*w) (3*(w-3*z))
    rw [show z-3*w+3*(w-3*z) = -8*z by ring,Int.natAbs_mul,Int.natAbs_mul,
      show (3:ℤ).natAbs = 3 by decide,show (-8:ℤ).natAbs = 8 by decide] at r'
    apply le_trans _ (Nat.mul_le_mul_right _ (by omega : 3 ≤ 4*R))
    omega
  simpa using combine rp (by decide) one two l r

lemma cube_leg {s f : ℤ} (hn : h ≠ 0) (ct : t.natAbs^3 ≤ 8*h.natAbs*W^3)
    (ds : D^2*s.natAbs ≤ X) (eq : t^3*s = h*b^2*f) :
    (b.natAbs*D)^2*f.natAbs ≤ 8*W^3*X := by
  have e := congrArg Int.natAbs eq
  simp only [Int.natAbs_mul,Int.natAbs_pow] at e
  apply Nat.le_of_mul_le_mul_left _ (Int.natAbs_pos.mpr hn)
  calc
    _ = D^2*(h.natAbs*b.natAbs^2*f.natAbs) := by ring
    _ = t.natAbs^3*(D^2*s.natAbs) := by rw [← e];ring
    _ ≤ 8*h.natAbs*W^3*X := Nat.mul_le_mul ct ds
    _ = _ := by ring

lemma Link.cubic_product (q : Link D E R X W N g x y a b t k u) (hn : h ≠ 0)
    (rp : 16 ≤ R) (dp : 0 < D) (ep : 0 < E)
    (l : t^3*x.s = h*b^2*(3*t-2*b*x.u)) (m : t^3*x.r = h*a^2*(a*x.v-3*b*x.u))
    (cost : (R^12*W^3*X)^2 ≤ (Z*(D*E))^3) : (a*b).natAbs ≤ Z := by
  have ct := q.cubic hn l
  rw [show 3*t-2*b*x.u = b*x.u-3*(a*x.v) by rw [← q.l];ring] at l
  rw [mul_assoc 3] at m
  have ba := cube_leg hn ct q.rx.ds l
  have ab := cube_leg hn ct q.rx.er m
  have lo : b.natAbs*D ≤ (b*x.u).natAbs := by
    rw [Int.natAbs_mul];exact Nat.mul_le_mul_left _ q.rx.du
  have hi : (b*x.u).natAbs ≤ R*(b.natAbs*D) := by
    rw [Int.natAbs_mul];exact (Nat.mul_le_mul_left _ q.rx.ud).trans_eq (by ring)
  have lo' : a.natAbs*E ≤ (a*x.v).natAbs := by
    rw [Int.natAbs_mul];exact Nat.mul_le_mul_left _ q.rx.ev
  have hi' : (a*x.v).natAbs ≤ R*(a.natAbs*E) := by
    rw [Int.natAbs_mul];exact (Nat.mul_le_mul_left _ q.rx.ve).trans_eq (by ring)
  have s : R^11*(8*W^3*X) ≤ R^12*W^3*X := by
    apply le_trans _ (le_of_eq (by ring : R^11*(R*W^3*X) = R^12*W^3*X))
    gcongr;omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos dp ep)
  rw [Int.natAbs_mul]
  convert product (by decide : 0 < 3) ((cubic_trap rp lo' hi ab ba).trans s)
    ((cubic_trap rp lo hi' ba ab).trans s) cost using 1
  ring

end PairBound.Mixed
