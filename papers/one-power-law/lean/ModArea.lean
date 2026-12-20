import ModTangent
import PairConfig

/-! Turn the divisibility statement into honest collinearity using
a narrow real bin, uniformly in the coefficients of the cubic. -/
namespace PairBound.Modular

variable {R X Q V Y A P : ℕ} {x y z : Point} {K : ℤ} {g : Cubic}

lemma narrow (s : Scale R X Q V Y) (a : Box R X Q V x) (b : Box R X Q V y)
    (same : bucket Y x = bucket Y y) : (du x y).natAbs*Y^2 ≤ Q^2 := by
  have xv : (0:ℝ) < x.v := by exact_mod_cast a.vp
  have yv : (0:ℝ) < y.v := by exact_mod_cast b.vp
  have d := bucket_spread s.yp (a.rangeU s).1 (b.rangeU s).1 same
  rw [Point.U,Point.U,div_sub_div _ _ xv.ne' yv.ne',abs_div,
    abs_of_pos (mul_pos xv yv),div_le_div_iff₀ (by positivity)
    (by have := s.yp; positivity),one_mul] at d
  have le : (x.v:ℝ)*y.v ≤ (Q:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast a.vq) (by exact_mod_cast b.vq) yv.le (by positivity)
  have e : |du x y| *(Y:ℤ)^2 ≤ (Q:ℤ)^2 := by
    rw [du,mul_comm y.u]
    exact_mod_cast d.trans le
  rw [← Int.natCast_natAbs] at e
  exact_mod_cast e

lemma area_small (s : Scale R X Q V Y) (a : Box R X Q V x)
    (b : Box R X Q V y) (c : Box R X Q V z)
    (xy : bucket Y x = bucket Y y) (xz : bucket Y x = bucket Y z) :
    (area x y z).natAbs*Y^2 ≤ 3*Q^2 := by
  rw [show area x y z = (du x y + du y z) + du z x by unfold area du;ring]
  apply (Nat.mul_le_mul_right _ (Int.natAbs_add_le ..)).trans
  rw [add_mul]
  apply (Nat.add_le_add (Nat.mul_le_mul_right _ (Int.natAbs_add_le ..))
    (narrow s c a xz.symm)).trans
  rw [add_mul]
  have l := narrow s a b xy
  have r := narrow s b c (xy.symm.trans xz)
  omega

theorem collinear (s : Scale R X Q V Y) (a : Box R X Q V x)
    (b : Box R X Q V y) (c : Box R X Q V z)
    (xy : bucket Y x = bucket Y y) (xz : bucket Y x = bucket Y z)
    (tiny : 3*Q^2 ≤ A^3*Y^2) (more : A < P) (cop : IsCoprime (P:ℤ) (3*K))
    (lx : g.eval x.u x.v = K) (ly : g.eval y.u y.v = K) (lz : g.eval z.u z.v = K)
    (n : near P x y) (m : near P x z) : area x y z = 0 := by
  by_contra h
  have le := Int.natAbs_le_of_dvd_ne_zero (area_dvd cop lx ly lz n m) h
  rw [Int.natAbs_pow,Int.natAbs_natCast] at le
  have k := (area_small s a b c xy xz).trans tiny
  have p := s.yp
  exact k.not_gt (Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_lt_pow_left more (by decide : 3 ≠ 0)).trans_le le) (by positivity))

end PairBound.Modular
