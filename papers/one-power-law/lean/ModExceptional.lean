import ModDirection
import PairBox

/-! Exceptional lines have a short intercept. This uses primality of
both coordinates, and lets us encode the first cofactor globally. -/
namespace PairBound.Modular
open Finset
open scoped Classical

structure Primes (L : ℕ) (x : Point) : Prop where
  pu : x.u.natAbs.Prime
  pv : x.v.natAbs.Prime
  uv : x.u.natAbs ≠ x.v.natAbs
  lu : L < x.u.natAbs
  lv : L < x.v.natAbs

def code (h b t : ℤ) (x : Point) :=
  t^3*x.s = h*b^2*(3*t-2*b*x.u)

def special (h : ℤ) (R D : ℕ) (x : Point) :=
  ∃ b t : ℤ, b.natAbs ≤ D ∧ t.natAbs ≤ 2*R ∧ t ≠ 0 ∧ code h b t x

variable {R X Q V D L : ℕ} {x : Point} {h a b t : ℤ}

lemma small_coprime {q u : ℤ} (prime : q.natAbs.Prime)
    (nz : u ≠ 0) (lt : u.natAbs < q.natAbs) : IsCoprime u q := by
  apply IsCoprime.symm
  rw [Int.isCoprime_iff_nat_coprime,prime.coprime_iff_not_dvd]
  exact fun d => lt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) d)

lemma intercept (pr : Primes L x) (cop : IsCoprime a b)
    (al : a.natAbs < L) (bl : b.natAbs < L)
    (an : a ≠ 0) (bn : b ≠ 0)
    (line : b*x.u - a*x.v = t) (c : code h b t x) : t ∣ 2*h := by
  have ab : IsCoprime (a*x.v) b :=
    cop.mul_left (small_coprime pr.pv bn (bl.trans pr.lv)).symm
  have au : IsCoprime (a*x.v) x.u :=
    (small_coprime pr.pu an (al.trans pr.lu)).mul_left
      (Int.isCoprime_iff_nat_coprime.mpr ((Nat.coprime_primes pr.pu pr.pv).mpr pr.uv)).symm
  have cb : IsCoprime t b := by
    rw [← line,sub_eq_neg_add,IsCoprime.add_mul_left_left_iff]
    exact ab.neg_left
  have cu : IsCoprime t x.u := by
    rw [← line,sub_eq_neg_add,IsCoprime.add_mul_right_left_iff]
    exact au.neg_left
  apply (cb.pow_right (n:=3) |>.mul_right cu).dvd_of_dvd_mul_left
  refine ⟨3*h*b^2-t^2*x.s,?_⟩
  unfold code at c
  linear_combination c

theorem short_code (box : Box R X Q V x) (pr : Primes L x)
    (hn : h ≠ 0) (small : h.natAbs ≤ R)
    (enough : (2*R)^3*V ≤ D^2) (cop : IsCoprime a b)
    (al : a.natAbs < L) (bl : b.natAbs < L)
    (tn : t ≠ 0) (line : b*x.u-a*x.v = t)
    (c : code h b t x) (d : t^3*x.r = h*a^2*(a*x.v-3*b*x.u)) :
    special h R D x := by
  have sn := mul_ne_zero (pow_ne_zero 3 tn) box.sp.ne'
  have rn := mul_ne_zero (pow_ne_zero 3 tn) box.rp.ne'
  have an : a ≠ 0 := by rintro rfl; simp [d] at rn
  have bn : b ≠ 0 := by rintro rfl; apply sn; simp [show t^3*x.s = _ from c]
  have tl := Int.natAbs_le_of_dvd_ne_zero (intercept pr cop al bl an bn line c)
    (mul_ne_zero (by decide : (2:ℤ) ≠ 0) hn)
  rw [Int.natAbs_mul,show (2:ℤ).natAbs = 2 by decide] at tl
  have tt := tl.trans (Nat.mul_le_mul_left 2 small)
  refine ⟨b,t,?_,tt,tn,c⟩
  have div : b^2 ∣ t^3*x.s := by
    unfold code at c
    rw [c]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have k := Int.natAbs_le_of_dvd_ne_zero div sn
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at k
  have sv : x.s.natAbs ≤ V := by have := box.sp; have := box.sv; omega
  have ge := k.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left tt 3) sv).trans enough)
  exact le_of_not_gt (fun lt => ge.not_gt (Nat.pow_lt_pow_left lt (by decide)))

end PairBound.Modular
