import TwinPrune

/-! Integer slope bins. All changes of scale are exact. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}

def index (x : Point) := x.u.natAbs / x.v.natAbs
def cell (D E M : ℕ) (x : Point) := index (rescale D E M x)

variable {x y : Point} {c : ℤ} {W : ℕ}

lemma del_bound (up : 0 ≤ x.u) (vp : 0 < x.v) :
    (delta (index x) x).natAbs ≤ x.v.natAbs := by
  have a := Nat.div_mul_le_self x.u.natAbs x.v.natAbs
  have b := Nat.lt_div_mul_add (a:=x.u.natAbs) (Int.natAbs_pos.mpr vp.ne')
  have e : delta (index x) x =
      (x.u.natAbs : ℤ) - ↑(x.u.natAbs / x.v.natAbs*x.v.natAbs) := by
    simp only [delta,index,Nat.cast_mul,Int.natAbs_of_nonneg up,Int.natAbs_of_nonneg vp.le]
  rw [e]
  omega

lemma narrow (r : Range D E R X x) (rp : 0 < R) (hp : 0 < D*E) (lo : M ≤ X)
    (hi : X ≤ M^2) (eq : eqn false x = h) (hr : h.natAbs ≤ R) :
    Narrow R X (D*E) M (cell D E M x) (rescale D E M x) := by
  let w := rescale D E M x
  have low : D*E ≤ w.v.natAbs := by
    simp only [w,rescale,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ r.ev
  have high : w.v.natAbs ≤ R*(D*E) := by
    simp only [w,rescale,Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left D r.ve).trans_eq (by ring)
  have dp := Nat.pos_of_mul_pos_right hp
  have up := r.up
  have vp := r.vp
  refine ⟨rp,hp,lo,hi,low,high,?_,del_bound ?_ ?_,?_,?_⟩
  · simpa only [rescale,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow] using r.ds
  · simp only [rescale]; positivity
  · simp only [rescale]; positivity
  · rw [Int.natAbs_natCast]
    change w.u.natAbs / w.v.natAbs ≤ _
    apply le_of_mul_le_mul_right _ (hp.trans_le low)
    apply (Nat.div_mul_le_self ..).trans
    apply le_trans _ (Nat.mul_le_mul_left (M*R) low)
    simp only [w,rescale,Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left _ r.ud).trans_eq (by ring)
  have e : err (rescale D E M x) = -h * (↑(M*(D*E)):ℤ)^2 := by
    rw [← eq]
    simp only [eqn,Bool.false_eq_true,ite_false,rescale,err,Nat.cast_mul]
    ring
  rw [e,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_pow,Int.natAbs_natCast]
  exact Nat.mul_le_mul_right _ hr

lemma close_cross (a : Narrow R X (D*E) M c (rescale D E M x))
    (b : Narrow R X (D*E) M c (rescale D E M y))
    (size : 2*R^2*(D*E) ≤ M*W) (mp : 0 < M) :
    (cross x y).natAbs ≤ W := by
  let u := rescale D E M x
  let v := rescale D E M y
  have e : (↑(M*(D*E)):ℤ)*cross x y = delta c u*v.v-delta c v*u.v := by
    simp only [u,v,delta,rescale,Nat.cast_mul,cross]
    ring
  have d := a.hp
  apply le_of_mul_le_mul_left _ (Nat.mul_pos mp d)
  rw [← Int.natAbs_natCast (M*(D*E)),← Int.natAbs_mul,e,Int.natAbs_natCast]
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul]
  apply (Nat.add_le_add (Nat.mul_le_mul a.delta_bound b.vq)
    (Nat.mul_le_mul b.delta_bound a.vq)).trans
  calc
    _ = 2*R^2*(D*E)*(D*E) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ size).trans_eq (by ring)

end PairBound.Twins
