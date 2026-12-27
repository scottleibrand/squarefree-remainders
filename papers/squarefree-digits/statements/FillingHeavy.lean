import RLSPlane
import RLSBridge
import PresetScale

/-! A short progression in a larger interval has only boundedly many
nonzero entries divisible by large odd squares, if the step is a power
of two. Primitive reduction removes every possible common power of two. -/
namespace Preset
open Finset ZMod AddChar BinaryLayer
open scoped ComplexConjugate Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {D : ℕ} [NeZero D] {H k i j b r l m a n p : ℕ} {s t u v : Finset ℕ}

namespace Filling
open RadicalSieve
open BinaryLayer.Switch
variable {U : ℝ} {K d q N Z : ℕ} {x y : ℤ}

theorem discount (hp : p^2 ∣ n) : rad n * p ≤ n := by
  obtain ⟨b,rfl⟩ := hp
  have u := rad_mul_le (p^2) b
  rw [rad_pow _ (by decide : 2 ≠ 0)] at u
  refine (Nat.mul_le_mul_right _ (u.trans (Nat.mul_le_mul (rad_le p) (rad_le b)))).trans_eq ?_
  ring

def marked (U : ℝ) (w : ℤ) :=
  w ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ U^4 ≤ p ∧ p^2 ∣ w.natAbs

lemma small_rad (up : 2 ≤ U) (v : (n:ℝ) ≤ U) (h : marked U (x+y*n)) :
    (rad (x+y*n).natAbs:ℝ) ≤ ht x y / U^2 := by
  obtain ⟨_,p,_,_,e,dv⟩ := h
  have lo := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) (rad (x+y*n).natAbs))
  have pr : (rad (x+y*n).natAbs:ℝ)*U^4 ≤ ((x+y*n).natAbs:ℝ) :=
    lo.trans (by exact_mod_cast discount dv)
  rw [natAbs_real,Int.cast_add,Int.cast_mul,Int.cast_natCast] at pr
  have hm : 0 ≤ ht x y := (abs_nonneg _).trans (ht_left x y)
  have q : |(y:ℝ)*n| ≤ ht x y * U := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
    exact mul_le_mul (ht_right ..) v (Nat.cast_nonneg _) hm
  have e2 : (rad (x+y*n).natAbs:ℝ)*U^4 ≤ ht x y * U^2 := by
    refine (pr.trans (abs_add_le ..)).trans ((add_le_add (ht_left x y) q).trans ?_)
    have c : 1+U ≤ U^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left c hm]
  rw [le_div_iff₀ (by nlinarith : 0 < U^2)]
  apply le_of_mul_le_mul_right _ (by nlinarith : 0 < U^2)
  linarith only [e2]

lemma reduction (dy : y.natAbs = 2^l) (n : ℕ) (h : marked U (x+y*n)) :
    marked U ((Plane.part (x,y)).1 + (Plane.part (x,y)).2*n) := by
  let z := Plane.part (x,y)
  have e : (x.gcd y:ℤ)*(z.1+z.2*n) = x+y*n := by
    have w := Plane.scale_part (x,y)
    rw [mul_add,← mul_assoc]
    exact congrArg (fun t : Plane.V => t.1+t.2*n) w
  obtain ⟨nz,p,pr,po,u,dv⟩ := h
  rw [← e,Int.natAbs_mul,Int.natAbs_natCast] at dv
  have c : (p^2).Coprime (x.gcd y) := by
    have m : x.gcd y ∣ 2^l := by rw [← dy];exact Nat.gcd_dvd_right ..
    exact Nat.Coprime.of_dvd_right m ((((Nat.coprime_primes pr Nat.prime_two).mpr po.ne').pow_left 2).pow_right l)
  exact ⟨right_ne_zero_of_mul (e.trans_ne nz),p,pr,po,u,c.dvd_of_dvd_mul_left dv⟩

#print axioms small_rad
#print axioms reduction
end Filling

end
end Preset
