import PairLiftsStatement

/-! A simple prime root admits at most one representative modulo
the prime square. All arguments count actual integer representatives. -/
namespace PairLifts
open Finset Polynomial

variable {F : ℤ[X]} {v a b : ℕ}

theorem mem_roots_iff : a ∈ roots F v ↔ a < v^2 ∧ (v:ℤ)^2 ∣ F.eval a := by
  simp only [roots,mem_filter,mem_range]

private theorem value (F : ℤ[X]) (a n : ℕ) :
    (F.map (Int.castRingHom (ZMod n))).eval (a:ZMod n) = ((F.eval (a:ℤ) : ℤ):ZMod n) := by
  simp

theorem root_mod (ha : a ∈ roots F v) :
    (F.map (Int.castRingHom (ZMod v))).eval (a:ZMod v) = 0 := by
  rw [value,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (mem_roots_iff.mp ha).2

theorem root_square (ha : a ∈ roots F v) :
    (F.map (Int.castRingHom (ZMod (v^2)))).eval (a:ZMod (v^2)) = 0 := by
  rw [value,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
  exact (mem_roots_iff.mp ha).2

private theorem delta_zero (e : (a:ZMod v)=b) :
    ((b:ZMod (v^2))-a)^2=0 := by
  have d := Nat.modEq_iff_dvd.mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp e)
  have dd : (v:ℤ)^2 ∣ ((b:ℤ)-a)^2 := pow_dvd_pow_of_dvd d _
  rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd] at dd
  push_cast at dd
  exact dd

private theorem taylor (ha : a ∈ roots F v) (hb : b ∈ roots F v) (e : (a:ZMod v)=b) :
    (v:ℤ)^2 ∣ F.derivative.eval (a:ℤ) * ((b:ℤ)-a) := by
  have h := Polynomial.eval_add_of_sq_eq_zero (F.map (Int.castRingHom (ZMod (v^2))))
    (a:ZMod (v^2)) (b-a) (delta_zero e)
  rw [add_sub_cancel,root_square ha,root_square hb,zero_add,derivative_map,value] at h
  rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact h.symm

theorem lift_unique (pr : v.Prime) (ha : a ∈ roots F v) (hb : b ∈ roots F v)
    (simple : ¬(v:ℤ) ∣ F.derivative.eval (a:ℤ)) (e : (a:ZMod v)=b) : a=b := by
  have h := taylor ha hb e
  rw [← Nat.cast_pow,← Int.dvd_natAbs,Int.ofNat_dvd,Int.natAbs_mul] at h
  have nd : ¬v ∣ (F.derivative.eval (a:ℤ)).natAbs := by
    rwa [← Int.ofNat_dvd, Int.dvd_natAbs]
  have co := (pr.coprime_pow_of_not_dvd (m:=2) nd).symm
  have d := co.dvd_of_dvd_mul_left h
  rw [← Int.ofNat_dvd,Int.dvd_natAbs] at d
  exact (Nat.modEq_iff_dvd.mpr d).eq_of_lt_of_lt (mem_roots_iff.mp ha).1
    (mem_roots_iff.mp hb).1

end PairLifts
