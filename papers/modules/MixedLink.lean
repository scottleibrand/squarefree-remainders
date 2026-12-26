import MixedClip
import TwinCost

/-! The divisor g absorbs the common part of the modulus and
the intercept. This leaves only W possible positive quotients. -/
namespace PairBound.Mixed
open Twins Binary Finset
open scoped Classical

variable {D E R X W N g : ℕ} {x y : Point} {a b t k u h : ℤ}

structure UnitPair (N : ℕ) (x : Point) : Prop where
  fst : IsCoprime (N:ℤ) x.u
  snd : IsCoprime (N:ℤ) x.v

structure Link (D E R X W N g : ℕ) (x y : Point) (a b t k u : ℤ) : Prop where
  rx : Range D E R X x
  ry : Range D E R X y
  dir : Direction D E R a b
  l : b*x.u-a*x.v = t
  m : b*y.u-a*y.v = t
  tn : t ≠ 0
  kn : k ≠ 0
  ak : a*k = y.u-x.u
  bk : b*k = y.v-x.v
  gn : g ∣ N
  et : t = g*u
  tw : u.natAbs ≤ W
  ux : UnitPair g x
  uy : UnitPair g y
  ua : IsCoprime (g:ℤ) a
  ub : IsCoprime (g:ℤ) b

lemma UnitPair.sub (e : UnitPair N x) (d : g ∣ N) : UnitPair g x :=
  ⟨e.fst.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr d),
   e.snd.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr d)⟩

lemma linked (rx : Range D E R X x) (ry : Range D E R X y)
    (cop : IsCoprime a b) (l : b*x.u-a*x.v = t) (m : b*y.u-a*y.v = t)
    (ne : xy x ≠ xy y) (tn : t ≠ 0) (np : 0 < N)
    (xx : UnitPair N x) (yy : UnitPair N y) (dv : (N:ℤ) ∣ Twins.cross x y)
    (ww : (Twins.cross x y).natAbs ≤ N*W) (td : 4*W ≤ D) (te : 4*W ≤ E) :
    ∃ g k u, Link D E R X W N g x y a b t k u := by
  obtain ⟨k,kn,e,f,p⟩ := parallel cop l m ne
  rw [← p] at dv ww
  obtain ⟨g,gn,u,et,tw⟩ := clip np kn dv ww
  have ux := xx.sub gn
  have uy := yy.sub gn
  obtain ⟨ua,ub⟩ := units cop ux.fst ux.snd l ⟨u,et⟩
  have un : u ≠ 0 := fun z => tn (by rw [et,z,mul_zero])
  have up := Int.natAbs_pos.mpr un
  refine ⟨g,k,u,rx,ry,⟨?_,?_,cop,?_,?_⟩,l,m,tn,kn,e,f,gn,et,tw,ux,uy,ua,ub⟩
  · intro z
    rw [z,zero_mul,sub_zero,et] at l
    have w := Int.natAbs_le_of_dvd_ne_zero (ux.fst.symm.dvd_of_dvd_mul_left
      (show x.u ∣ (g:ℤ)*u from l ▸ dvd_mul_left ..)) un
    have := rx.du
    omega
  · intro z
    rw [z,zero_mul,zero_sub,et] at l
    have w := Int.natAbs_le_of_dvd_ne_zero (ux.snd.symm.dvd_of_dvd_mul_left
      (show x.v ∣ (g:ℤ)*u by rw [← l];exact dvd_neg.mpr (dvd_mul_left ..))) un
    have := rx.ev
    omega
  · have d : a.natAbs ≤ (y.u-x.u).natAbs := by
      rw [← e,Int.natAbs_mul];exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr kn)
    have := rx.up
    have := ry.up
    have := rx.ud
    have := ry.ud
    omega
  have d : b.natAbs ≤ (y.v-x.v).natAbs := by
    rw [← f,Int.natAbs_mul];exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr kn)
  have := rx.vp
  have := ry.vp
  have := rx.ve
  have := ry.ve
  omega

lemma Link.cubic (q : Link D E R X W N g x y a b t k u) (hn : h ≠ 0)
    (l : t^3*x.s = h*b^2*(3*t-2*b*x.u)) : t.natAbs^3 ≤ 8*h.natAbs*W^3 := by
  have d : (g:ℤ) ∣ t := ⟨u,q.et⟩
  have p := recover (q.ub.mul_right q.ux.fst) (P:=h*b^2) (L:=3*t-2*b*x.u)
    (by rw [← mul_assoc 2,sub_add_cancel]; exact dvd_mul_of_dvd_right d _)
    (by rw [← l];exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd d 3) _)
  rw [← mul_assoc] at p
  have v := Int.natAbs_le_of_dvd_ne_zero ((q.ub.pow_left.pow_right).dvd_of_dvd_mul_right p)
    (mul_ne_zero (by decide : (8:ℤ) ≠ 0) hn)
  rw [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul] at v
  rw [q.et,Int.natAbs_mul,Int.natAbs_natCast,mul_pow]
  exact Nat.mul_le_mul v (Nat.pow_le_pow_left q.tw _)

lemma Link.quartic (q : Link D E R X W N g x y a b t k u) (hn : h ≠ 0)
    (l : t^3*pairDiff x.s y.s x.v y.v = h*b^2*divided t a x.v y.v) :
    t.natAbs^3 ≤ 8*h.natAbs*k.natAbs*W^3 := by
  have d : (g:ℤ) ∣ t := ⟨u,q.et⟩
  let L := t*(x.v+y.v)-2*a*x.v*y.v
  have e : t^3*pairDiff x.s y.s x.v y.v = h*k*b^3*L := by
    rw [l,divided,← q.bk];unfold L;ring
  have p := recover ((q.ua.mul_right q.ux.snd).mul_right q.uy.snd) (P:=h*k*b^3) (L:=L)
    (by unfold L; rw [← mul_assoc 2,← mul_assoc 2,sub_add_cancel];exact dvd_mul_of_dvd_left d _)
    (by rw [← e];exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd d 3) _)
  rw [← mul_assoc,← mul_assoc] at p
  have v := Int.natAbs_le_of_dvd_ne_zero ((q.ub.pow_left.pow_right).dvd_of_dvd_mul_right p)
    (mul_ne_zero (mul_ne_zero (by decide : (8:ℤ) ≠ 0) hn) q.kn)
  rw [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_mul] at v
  rw [q.et,Int.natAbs_mul,Int.natAbs_natCast,mul_pow]
  exact Nat.mul_le_mul v (Nat.pow_le_pow_left q.tw _)

end PairBound.Mixed
