import MixedCubic

/-! Quartic elimination in real size, without a hypothesis on
the size of the intercept. -/
namespace PairBound.Mixed
open Twins

def bracket (z w r s : ℤ) := z*(r+s)-w*(r+3*s)

variable {D E R H A B : ℕ} {z w r s q p : ℤ}
structure Scale (D R : ℕ) (q p : ℤ) : Prop where
  qp : 0 < q
  pp : 0 < p
  lo : D ≤ q.natAbs
  lp : D ≤ p.natAbs
  hi : q.natAbs ≤ R*D
  hp : p.natAbs ≤ R*D

lemma Scale.sum (c : Scale D R q p) : D ≤ (q+p).natAbs ∧
    (q+p).natAbs ≤ 4*R*D ∧ (q+3*p).natAbs ≤ 4*R*D := by
  obtain ⟨a,b,d,_,u,v⟩ := c
  rw [mul_assoc]
  omega

lemma Scale.elim (d : Scale D R q p) (e : Scale E R r s) :
    D*E ≤ (2*q*s + 2*r*p + 8*p*s).natAbs := by
  have t : q.natAbs*s.natAbs ≤ (2*q*s+2*r*p+8*p*s).natAbs := by
    have qp := d.qp
    have pp := d.pp
    have rp := e.qp
    have sp := e.pp
    rw [← Int.natAbs_mul,mul_assoc 2,mul_assoc 2 r,mul_assoc 8]
    have h : 0 < q*s := by positivity
    have i : 0 < r*p := by positivity
    have j : 0 < p*s := by positivity
    omega
  exact (Nat.mul_le_mul d.lo e.lp).trans t

lemma quartic_trap (rp : 16 ≤ R) (lo : B ≤ z.natAbs) (hi : w.natAbs ≤ R*A)
    (d : Scale D R q p) (e : Scale E R r s)
    (l : B^3*(D*(bracket z w r s).natAbs) ≤ H)
    (m : A^3*(E*(bracket w z q p).natAbs) ≤ H) :
    B^4*(D*E) ≤ R^11*H := by
  apply combine rp (by decide) _ _ l m
  · have h := Int.natAbs_add_le (bracket z w r s) (w*(r+3*s))
    rw [bracket,sub_add_cancel,Int.natAbs_mul,Int.natAbs_mul] at h
    have j := ((Nat.mul_le_mul lo e.sum.1).trans h).trans
      (Nat.add_le_add_left (Nat.mul_le_mul hi e.sum.2.2) _)
    apply le_trans (b:=D*(B*E)) (by exact le_of_eq (by ring))
    apply (Nat.mul_le_mul_left D j).trans_eq
    unfold bracket; ring
  have h := Int.natAbs_add_le (bracket z w r s*(q+p)) (bracket w z q p*(r+3*s))
  rw [show bracket z w r s*(q+p)+bracket w z q p*(r+3*s) =
    -z*(2*q*s+2*r*p+8*p*s) by unfold bracket;ring,Int.natAbs_mul,Int.natAbs_neg,
    Int.natAbs_mul,Int.natAbs_mul] at h
  apply ((Nat.mul_le_mul lo (d.elim e)).trans h).trans
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ d.sum.2.1) (Nat.mul_le_mul_left _ e.sum.2.2)).trans_eq
  ring

end PairBound.Mixed
