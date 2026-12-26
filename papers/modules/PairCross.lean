import PairMap
import PairSlope

/-! A strict real estimate forces the integral cross product to vanish. -/
namespace PairBound
open Finset
noncomputable section

def Point.base (p : Point) : Prop := 0 < p.v ∧ 0 < p.s
def Point.denom (p : Point) : ℝ := (p.v:ℝ)*p.s

def realCross (z p q r : Point) :=
  (z.U-p.U)*(q.U-r.U)*(z.V-r.V)*(q.V-p.V) -
  (z.U-r.U)*(q.U-p.U)*(z.V-p.V)*(q.V-r.V)

variable {z p q r : Point}

lemma du_eq (hp : p.base) (hq : q.base) :
    (du p q:ℝ) = (p.U-q.U)*(p.v:ℝ)*q.v := by
  have a := hp.1
  have b := hq.1
  unfold du Point.U
  push_cast
  field_simp

lemma dv_eq (hp : p.base) (hq : q.base) :
    (dv p q:ℝ) = (p.V-q.V)*(p.s:ℝ)*q.s :=
  du_eq (p:=p.swap) (q:=q.swap) ⟨hp.2,hp.1⟩ ⟨hq.2,hq.1⟩

lemma cross_eq (hz : z.base) (hp : p.base) (hq : q.base) (hr : r.base) :
    (cross z p q r:ℝ) = realCross z p q r * (z.denom*p.denom*q.denom*r.denom) := by
  unfold cross realCross Point.denom
  push_cast
  rw [du_eq hz hp,du_eq hq hr,dv_eq hz hr,dv_eq hq hp,du_eq hz hr,
    du_eq hq hp,dv_eq hz hp,dv_eq hq hr]
  ring

lemma cast_small {x : ℤ} (h : |(x:ℝ)| < 1) : x = 0 := by
  have a : |x| < 1 := by exact_mod_cast h
  have := abs_lt.mp a
  omega

lemma Point.denom_pos (h : p.base) : 0 < p.denom :=
  mul_pos (by exact_mod_cast h.1) (by exact_mod_cast h.2)

variable {ι : Type} {P : ι → Point} {S : Finset ι} {δ η t B : ℝ}

theorem force_flat (pos : ∀ i ∈ S, (P i).base)
    (den : ∀ i ∈ S, (P i).denom ≤ B)
    (near : ∀ i ∈ S, ∀ j ∈ S, Near δ η t ((P i).U-(P j).U) ((P i).V-(P j).V))
    (tiny : 4*δ^3*η*B^4 < 1) : flat P S := by
  intro a ha b hb c hc d hd
  apply cast_small
  rw [cross_eq (pos a ha) (pos b hb) (pos c hc) (pos d hd),abs_mul,
    abs_of_pos (mul_pos (mul_pos (mul_pos (Point.denom_pos (pos a ha))
      (Point.denom_pos (pos b hb))) (Point.denom_pos (pos c hc)))
        (Point.denom_pos (pos d hd)))]
  have small : |realCross (P a) (P b) (P c) (P d)| ≤ 4*δ^3*η :=
    cancellation (near a ha b hb) (near c hc d hd) (near a ha d hd) (near c hc b hb)
  have nn (i : ι) (hi : i ∈ S) := (Point.denom_pos (pos i hi)).le
  have bn := (nn a ha).trans (den a ha)
  have big : (P a).denom*(P b).denom*(P c).denom*(P d).denom ≤ B^4 := by
    rw [show B^4 = B*B*B*B by ring]
    exact mul_le_mul (mul_le_mul (mul_le_mul (den a ha) (den b hb) (nn b hb) bn)
      (den c hc) (nn c hc) (mul_nonneg bn bn)) (den d hd) (nn d hd)
      (mul_nonneg (mul_nonneg bn bn) bn)
  exact lt_of_le_of_lt (mul_le_mul small big
    (mul_nonneg (mul_nonneg (mul_nonneg (nn a ha) (nn b hb)) (nn c hc)) (nn d hd))
    ((abs_nonneg _).trans small)) tiny

end
end PairBound
