import TwinCubicSize

/-! A bound uniform over the free middle coefficient. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

variable {x y : Point} {a b t r v s u : ℤ} {W : ℕ}

lemma divided_large (an : a ≠ 0) (rt : 4*W ≤ r.natAbs) (vt : 4*W ≤ v.natAbs)
    (tw : t.natAbs ≤ W) (bv : b.natAbs ≤ (v-r).natAbs) :
    b.natAbs*(a.natAbs*r.natAbs*v.natAbs) ≤ (divided t a r v).natAbs := by
  rw [divided,Int.natAbs_mul]
  apply Nat.mul_le_mul bv
  have u := Int.natAbs_sub_le (t*(r+v)) (t*(r+v)-2*a*r*v)
  rw [sub_sub_cancel,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,
    show (2:ℤ).natAbs = 2 by decide,mul_assoc 2,mul_assoc 2] at u
  have z := Nat.mul_le_mul tw (Int.natAbs_add_le r v)
  rw [mul_add] at z
  have a1 := Nat.mul_le_mul_right r.natAbs vt
  have a2 := Nat.mul_le_mul_right v.natAbs rt
  rw [mul_assoc,mul_comm v.natAbs r.natAbs] at a1
  rw [mul_assoc] at a2
  have lo := Nat.le_mul_of_pos_left (r.natAbs*v.natAbs) (Int.natAbs_pos.mpr an)
  rw [mul_assoc] at u ⊢
  omega

lemma quartic_size (hn : h ≠ 0) (an : a ≠ 0) (ep : 0 < E)
    (ve : v.natAbs ≤ R*E) (re : r.natAbs ≤ R*E)
    (er : E ≤ r.natAbs) (ev : E ≤ v.natAbs) (te : 4*W ≤ E)
    (tw : t.natAbs ≤ W) (ds : D^2*s.natAbs ≤ X) (du : D^2*u.natAbs ≤ X)
    (bv : b.natAbs ≤ (v-r).natAbs)
    (eq : t^3*pairDiff s u r v = h*b^2*divided t a r v) :
    a.natAbs*b.natAbs^3*D^2 ≤ 2*R^2*W^3*X := by
  have d := divided_large an (te.trans er) (te.trans ev) tw bv
  have p : D^2*(pairDiff s u r v).natAbs ≤ X*(R*E)^2 + X*(R*E)^2 := by
    apply (Nat.mul_le_mul_left _ (Int.natAbs_sub_le ..)).trans
    simp only [Int.natAbs_mul,Int.natAbs_pow,mul_add,← mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul ds (Nat.pow_le_pow_left ve 2))
      (Nat.mul_le_mul du (Nat.pow_le_pow_left re 2))
  have c := congrArg Int.natAbs eq
  simp only [Int.natAbs_mul,Int.natAbs_pow] at c
  have hh := Nat.le_mul_of_pos_left (b.natAbs^2) (Int.natAbs_pos.mpr hn)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < E^2)
  calc
    _ ≤ a.natAbs*b.natAbs^3*D^2*(r.natAbs*v.natAbs) := by
      rw [sq E];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul er ev)
    _ = D^2*(b.natAbs^2*(b.natAbs*(a.natAbs*r.natAbs*v.natAbs))) := by ring
    _ ≤ D^2*(h.natAbs*b.natAbs^2*(divided t a r v).natAbs) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hh d)
    _ = t.natAbs^3*(D^2*(pairDiff s u r v).natAbs) := by rw [← c];ring
    _ ≤ W^3*(X*(R*E)^2 + X*(R*E)^2) := Nat.mul_le_mul (Nat.pow_le_pow_left tw 3) p
    _ = _ := by ring

lemma Link.quartic_product (q : Link D E R X W x y a b t) (hn : h ≠ 0)
    (l : t^3*pairDiff x.s y.s x.v y.v = h*b^2*divided t a x.v y.v)
    (m : (-t)^3*pairDiff x.r y.r x.u y.u = (-h)*a^2*divided (-t) b x.u y.u)
    (cost : (2*R^2*W^3*X)^2 ≤ Z^4*(D*E)^2) : (a*b).natAbs ≤ Z := by
  have wp := (Int.natAbs_pos.mpr q.tn).trans_le q.tw
  have dp : 0 < D := by have := q.td;omega
  have ep : 0 < E := by have := q.te;omega
  have i := quartic_size hn q.an ep q.ry.ve q.rx.ve q.rx.ev q.ry.ev q.te q.tw
    q.rx.ds q.ry.ds q.bv l
  have j := quartic_size (neg_ne_zero.mpr hn) q.bn dp q.ry.ud q.rx.ud q.rx.du q.ry.du
    q.td (by rw [Int.natAbs_neg];exact q.tw) q.rx.er q.ry.er q.au m
  have z : (a*b).natAbs^4*(D*E)^2 ≤ Z^4*(D*E)^2 := by
    apply le_trans _ cost
    rw [Int.natAbs_mul]
    convert Nat.mul_le_mul i j using 1 <;> ring
  have ge := Nat.le_of_mul_le_mul_right z (by positivity)
  exact le_of_not_gt fun gt => ge.not_gt (Nat.pow_lt_pow_left gt (by decide))

end PairBound.Twins
