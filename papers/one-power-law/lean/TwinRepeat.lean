import TwinVolume

/-! Separate solutions having the same ordered pair q,r. The modulus
(qr)^2 divides h times the difference, without a coprimality hypothesis. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}
variable {x y : Point}

def mass (h : ℤ) (x : Point) := (↑h.natAbs:ℤ)*x.u^2*x.s
def band (h : ℤ) (x : Point) := (mass h x).natAbs / (x.u*x.v).natAbs^2

lemma repeat_dvd (ex : eqn false x = h) (ey : eqn false y = h) (same : xy x = xy y) :
    (x.u*x.v)^2 ∣ mass h x-mass h y := by
  have a : x.u = y.u := congrArg Prod.fst same
  have b : x.v = y.v := congrArg Prod.snd same
  change x.u^2*x.s - x.v^2*x.r = h at ex
  change y.u^2*y.s - y.v^2*y.r = h at ey
  unfold mass
  rw [← a,← b] at ey
  rw [← a]
  have e : h*x.u^2*x.s - h*x.u^2*y.s =
      (x.u*x.v)^2 * (x.r*y.s-x.s*y.r) := by
    linear_combination x.u^2*y.s*ex - x.u^2*x.s*ey
  rcases (Int.natAbs_eq_iff (a:=h)).mp rfl with w|w
  · rw [← w]; exact ⟨_,e⟩
  refine ⟨-(x.r*y.s-x.s*y.r),?_⟩
  rw [show (↑h.natAbs:ℤ) = -h by omega]
  linear_combination -e

lemma same_point (vx : Volume X x) (vy : Volume X y) (hn : h ≠ 0)
    (ex : eqn false x = h) (ey : eqn false y = h) (same : xy x = xy y)
    (tag : band h x = band h y) : x = y := by
  have a : x.u = y.u := congrArg Prod.fst same
  have b : x.v = y.v := congrArg Prod.snd same
  have u := vx.up
  have v := vx.vp
  have hp := Int.natAbs_pos.mpr hn
  have nonneg (z : Point) (w : Volume X z) : 0 ≤ mass h z := by
    have sp := w.sp
    unfold mass
    positivity
  unfold band at tag
  rw [← a,← b] at tag
  have close := Modular.close (by positivity : 0 < (x.u*x.v).natAbs^2)
    (nonneg x vx) (nonneg y vy) tag
  have e : mass h x = mass h y := by
    by_contra ne
    have le := Int.natAbs_le_of_dvd_ne_zero (repeat_dvd ex ey same) (sub_ne_zero.mpr ne)
    rw [Int.natAbs_pow] at le
    exact close.not_ge le
  unfold mass at e
  rw [← a] at e
  have s := mul_left_cancel₀ (by positivity : (↑h.natAbs:ℤ)*x.u^2 ≠ 0) e
  change x.u^2*x.s - x.v^2*x.r = h at ex
  change y.u^2*y.s - y.v^2*y.r = h at ey
  rw [← a,← b,← s] at ey
  have r : x.r = y.r := by
    apply mul_left_cancel₀ (by positivity : x.v^2 ≠ 0)
    linear_combination ey - ex
  cases x
  cases y
  simp_all only

lemma band_bound (vx : Volume X x) (hr : h.natAbs ≤ R)
    (big : X ≤ (R*(x.u*x.v).natAbs)^2) : band h x ≤ R^3 := by
  unfold band mass
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,mul_assoc]
  apply Nat.div_le_of_le_mul
  apply (Nat.mul_le_mul hr vx.left).trans
  rw [Int.natAbs_mul] at big
  exact (Nat.mul_le_mul_left R big).trans_eq (by ring)

end PairBound.Twins
