import TwinQuartic

/-! Geometry and divisibility of a line through two distinct points. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

structure Range (D E R X : ℕ) (p : Point) : Prop where
  up : 0 < p.u
  vp : 0 < p.v
  sp : 0 < p.s
  rp : 0 < p.r
  du : D ≤ p.u.natAbs
  ev : E ≤ p.v.natAbs
  ud : p.u.natAbs ≤ R*D
  ve : p.v.natAbs ≤ R*E
  ds : D^2*p.s.natAbs ≤ X
  er : E^2*p.r.natAbs ≤ X

variable {x y : Point} {a b t : ℤ} {W : ℕ}

def cross (x y : Point) := x.u*y.v-y.u*x.v

lemma parallel (cop : IsCoprime a b) (l : b*x.u-a*x.v = t) (m : b*y.u-a*y.v = t)
    (ne : xy x ≠ xy y) : ∃ k : ℤ, k ≠ 0 ∧ a*k = y.u-x.u ∧ b*k = y.v-x.v ∧
      k*t = cross x y := by
  obtain ⟨c,d,e⟩ := cop
  let k := c*(y.u-x.u)+d*(y.v-x.v)
  have u : a*k = y.u-x.u := by
    unfold k
    linear_combination (y.u-x.u)*e+d*l-d*m
  have v : b*k = y.v-x.v := by
    unfold k
    linear_combination (y.v-x.v)*e-c*l+c*m
  refine ⟨k,?_,u,v,?_⟩
  · intro z
    simp only [z,mul_zero] at u v
    exact ne (Prod.ext (sub_eq_zero.mp u.symm).symm (sub_eq_zero.mp v.symm).symm)
  unfold cross
  linear_combination -k*l + x.u*v - x.v*u

structure Link (D E R X W : ℕ) (x y : Point) (a b t : ℤ) : Prop where
  rx : Range D E R X x
  ry : Range D E R X y
  cop : IsCoprime a b
  l : b*x.u-a*x.v = t
  m : b*y.u-a*y.v = t
  tn : t ≠ 0
  tw : t.natAbs ≤ W
  td : 4*W ≤ D
  te : 4*W ≤ E
  an : a ≠ 0
  bn : b ≠ 0
  au : a.natAbs ≤ (y.u-x.u).natAbs
  bv : b.natAbs ≤ (y.v-x.v).natAbs

lemma linked (rx : Range D E R X x) (ry : Range D E R X y)
    (cop : IsCoprime a b) (l : b*x.u-a*x.v = t) (m : b*y.u-a*y.v = t)
    (ne : xy x ≠ xy y) (tn : t ≠ 0)
    (ww : (cross x y).natAbs ≤ W) (td : 4*W ≤ D) (te : 4*W ≤ E) :
    Link D E R X W x y a b t := by
  obtain ⟨k,kn,u,v,h⟩ := parallel cop l m ne
  have tw : t.natAbs ≤ W := by
    rw [← h,Int.natAbs_mul] at ww
    exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr kn)).trans ww
  have z := Int.natAbs_pos.mpr tn
  refine ⟨rx,ry,cop,l,m,tn,tw,td,te,?_,?_,?_,?_⟩
  · intro eq
    rw [eq,zero_mul,sub_zero] at l
    have u := (Int.natAbs_le_of_dvd_ne_zero (show x.u ∣ t by rw [← l];exact dvd_mul_left ..) tn)
    have := rx.du
    omega
  · intro eq
    rw [eq,zero_mul,zero_sub] at l
    have u := Int.natAbs_le_of_dvd_ne_zero (show x.v ∣ t by
      rw [← l]; exact dvd_neg.mpr (dvd_mul_left ..)) tn
    have := rx.ev
    omega
  · rw [← u,Int.natAbs_mul];exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr kn)
  rw [← v,Int.natAbs_mul];exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr kn)

lemma Link.directions (z : Link D E R X W x y a b t) :
    a.natAbs ≤ R*D ∧ b.natAbs ≤ R*E := by
  obtain ⟨xu,xv,_,_,_,_,ux,vx,_⟩ := z.rx
  obtain ⟨yu,yv,_,_,_,_,uy,vy,_⟩ := z.ry
  exact ⟨z.au.trans (by omega),z.bv.trans (by omega)⟩

end PairBound.Twins
