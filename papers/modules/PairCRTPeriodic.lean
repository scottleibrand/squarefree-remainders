import PairCRTStatement

/-! The arithmetic weight on integers only depends on the two residues
modulo hpq. This holds equally for negative entries of either tent. -/
namespace PairCRT
open PairSieve
open scoped Classical

theorem unit_int (v : ℤ) (m : ℕ) : IsUnit (v:ZMod m) ↔ v.natAbs.Coprime m := by
  cases v with
  | ofNat n => simpa using ZMod.isUnit_iff_coprime n m
  | negSucc n =>
    rw [Int.negSucc_eq, Int.cast_neg, IsUnit.neg_iff, Int.natAbs_neg]
    rw [← Int.natCast_succ]
    simpa only [Int.natAbs_natCast, Int.cast_natCast] using ZMod.isUnit_iff_coprime (n+1) m

theorem congruence (h : ℕ) (t v j : ℤ) :
    weight h t v j ↔ IsUnit (v:ZMod h) ∧ (j:ZMod h)*v^2+t = 0 := by
  rw [weight, unit_int, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

private theorem periodic_cast {m n : ℕ} [NeZero n] (dvd : m ∣ n) (x : ℤ) :
    (((x:ZMod n).val:ℤ) : ZMod m) = (x:ZMod m) := by
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_intCast dvd]

private theorem periodic_quad {p n : ℕ} [NeZero n] (dvd : p ∣ n) (t v j : ℤ) :
    quad p ((j:ZMod n).val*(↑(v:ZMod n).val:ℤ)^2+t) = quad p (j*v^2+t) := by
  unfold quad
  by_cases pr : p.Prime
  · simp only [dite_eq_left pr, Int.cast_add, Int.cast_mul, Int.cast_pow,
      periodic_cast dvd j, periodic_cast dvd v]
  · simp [pr]

theorem term_periodic {h p q : ℕ} [NeZero (h*p*q)] (t v j : ℤ) :
    term h p q t (v : ZMod (h*p*q)).val (j : ZMod (h*p*q)).val = term h p q t v j := by
  have hd : h ∣ h*p*q := dvd_mul_of_dvd_left (dvd_mul_right h p) q
  have pd : p ∣ h*p*q := dvd_mul_of_dvd_left (dvd_mul_left p h) q
  unfold term
  apply if_congr _ _ rfl
  · rw [congruence, congruence, periodic_cast hd v, periodic_cast hd j]
  · rw [periodic_quad pd, periodic_quad (dvd_mul_left q (h*p))]

#print axioms PairCRT.term_periodic
end PairCRT
