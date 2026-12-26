import MixedTrap

/-! A uniform product estimate for two points on a pure quartic
level, allowing an arbitrarily large common divisor of the shifts. -/
namespace PairBound.Mixed
open Twins

variable {D E R X W N g Z : ℕ} {x y : Point} {a b t k u h : ℤ}

lemma quartic_leg {p q r s f : ℤ} (hn : h ≠ 0) (kn : k ≠ 0)
    (ct : t.natAbs^3 ≤ 8*h.natAbs*k.natAbs*W^3)
    (ds : D^2*p.natAbs ≤ X) (dt : D^2*q.natAbs ≤ X)
    (rs : Scale E R r s) (eq : t^3*pairDiff p q r s = h*k*b^3*f) :
    (b.natAbs*D)^3*(D*f.natAbs) ≤ 16*R^2*W^3*X*(D*E)^2 := by
  have e := congrArg Int.natAbs eq
  simp only [Int.natAbs_mul,Int.natAbs_pow] at e
  have z : D^2*(pairDiff p q r s).natAbs ≤ X*(R*E)^2 + X*(R*E)^2 := by
    apply (Nat.mul_le_mul_left _ (Int.natAbs_sub_le ..)).trans
    simp only [Int.natAbs_mul,Int.natAbs_pow,mul_add,← mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul ds (Nat.pow_le_pow_left rs.hp 2))
      (Nat.mul_le_mul dt (Nat.pow_le_pow_left rs.hi 2))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Int.natAbs_pos.mpr hn) (Int.natAbs_pos.mpr kn))
  calc
    _ = D^4*(h.natAbs*k.natAbs*b.natAbs^3*f.natAbs) := by ring
    _ = D^2*(t.natAbs^3*(D^2*(pairDiff p q r s).natAbs)) := by rw [← e];ring
    _ ≤ D^2*(8*h.natAbs*k.natAbs*W^3*(X*(R*E)^2 + X*(R*E)^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul ct z)
    _ = _ := by ring

lemma Link.quartic_product (q : Link D E R X W N g x y a b t k u) (hn : h ≠ 0)
    (rp : 16 ≤ R) (dp : 0 < D) (ep : 0 < E)
    (l : t^3*pairDiff x.s y.s x.v y.v = h*b^2*divided t a x.v y.v)
    (m : (-t)^3*pairDiff x.r y.r x.u y.u = (-h)*a^2*divided (-t) b x.u y.u)
    (cost : R^14*W^3*X ≤ Z^2*(D*E)) : (a*b).natAbs ≤ Z := by
  have ct := q.quartic hn l
  have d : Scale D R x.u y.u := ⟨q.rx.up,q.ry.up,q.rx.du,q.ry.du,q.rx.ud,q.ry.ud⟩
  have e : Scale E R x.v y.v := ⟨q.rx.vp,q.ry.vp,q.rx.ev,q.ry.ev,q.rx.ve,q.ry.ve⟩
  have ba := quartic_leg hn q.kn ct q.rx.ds q.ry.ds e (b:=b)
    (f:=bracket (b*x.u) (a*x.v) x.v y.v)
    (by rw [l,divided,← q.bk,← q.l];unfold bracket;ring)
  have ab := quartic_leg (neg_ne_zero.mpr hn) q.kn (t:=-t) (W:=W)
    (by rw [Int.natAbs_neg,Int.natAbs_neg];exact ct) q.rx.er q.ry.er d (b:=a)
    (f:=bracket (a*x.v) (b*x.u) x.u y.u)
    (by rw [m,divided,← q.ak,← q.l];unfold bracket;ring)
  rw [mul_comm E D] at ab
  have lo : b.natAbs*D ≤ (b*x.u).natAbs := by
    rw [Int.natAbs_mul];exact Nat.mul_le_mul_left _ q.rx.du
  have hi : (b*x.u).natAbs ≤ R*(b.natAbs*D) := by
    rw [Int.natAbs_mul];exact (Nat.mul_le_mul_left _ q.rx.ud).trans_eq (by ring)
  have lo' : a.natAbs*E ≤ (a*x.v).natAbs := by
    rw [Int.natAbs_mul];exact Nat.mul_le_mul_left _ q.rx.ev
  have hi' : (a*x.v).natAbs ≤ R*(a.natAbs*E) := by
    rw [Int.natAbs_mul];exact (Nat.mul_le_mul_left _ q.rx.ve).trans_eq (by ring)
  have s {B : ℕ} (j : B^4*(D*E) ≤ R^11*(16*R^2*W^3*X*(D*E)^2)) :
      B^4 ≤ (Z*(D*E))^2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos dp ep)
    apply j.trans
    calc
      _ ≤ R^11*(R*R^2*W^3*X*(D*E)^2) := by gcongr
      _ = R^14*W^3*X*(D*E)^2 := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ cost).trans_eq (by ring)
  have i := quartic_trap rp lo hi' d e ba ab
  have j := quartic_trap rp lo' hi e d ab ba
  rw [mul_comm E D] at j
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos dp ep)
  rw [Int.natAbs_mul]
  convert product (Z:=Z*(D*E)) (by decide : 0 < 4) (s j) (s i) (by exact le_of_eq (by ring)) using 1
  ring

end PairBound.Mixed
