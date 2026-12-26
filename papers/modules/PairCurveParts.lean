import PairCurveStatement
import Mathlib.Tactic.Ring
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases

/-! Elementary facts for the rational descent. For positive rationals
we measure the larger of reduced numerator and denominator. -/
namespace PairSingular.Curve

def height (x : ℚ) : ℕ := max x.num.natAbs x.den

theorem height_pos (x : ℚ) : 0 < height x :=
  x.den_pos.trans_le (le_max_right _ _)

theorem parts {x : ℚ} (xp : 0 < x) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ x = a / (b : ℚ) ∧ height x = max a b := by
  have p := Rat.num_pos.mpr xp
  refine ⟨x.num.natAbs, x.den, by omega, x.den_pos, x.reduced, ?_, rfl⟩
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg p.le, Rat.num_div_den]

theorem scale {x : ℚ} {n d : ℕ} (xp : 0 < x) (dp : 0 < d) (r : x = n / (d : ℚ)) :
    ∃ k : ℕ, 0 < k ∧ k ∣ n ∧ k ∣ d ∧ max n d = k * height x := by
  obtain ⟨a,b,_,bp,co,e,h⟩ := parts xp
  have eq : a*d=n*b := by
    rw [e, div_eq_div_iff (by positivity) (by positivity)] at r
    exact_mod_cast r
  have dv : b ∣ d := co.symm.dvd_of_dvd_mul_left (eq.symm ▸ dvd_mul_left b n)
  obtain ⟨k,rfl⟩ := dv
  have kp : 0 < k := Nat.pos_of_mul_pos_left dp
  have ne : n = k*a := by
    apply mul_right_cancel₀ bp.ne'
    rw [← eq]
    ring
  rw [ne,h,mul_comm b k]
  exact ⟨k,kp,dvd_mul_right _ _,dvd_mul_right _ _, Nat.mul_max_mul_left _ _ _⟩

theorem height_le {x : ℚ} {n d : ℕ} (xp : 0 < x) (dp : 0 < d)
    (r : x = n / (d : ℚ)) : height x ≤ max n d := by
  obtain ⟨k,kp,_,_,e⟩ := scale xp dp r
  rw [e]
  exact Nat.le_mul_of_pos_left _ kp

theorem split {m f : ℕ} (mp : 0 < m) (sq : IsSquare (m*f)) :
    ∃ t u : ℕ, m = m.gcd f * t^2 ∧ f = m.gcd f * u^2 := by
  obtain ⟨a,b,co,ma,fb⟩ := Nat.exists_coprime m f
  have gp := Nat.gcd_pos_of_pos_left f mp
  have ss : IsSquare (a*b : ℕ) := by
    rw [← Rat.isSquare_natCast_iff]
    obtain ⟨v,h⟩ := Rat.isSquare_natCast_iff.mpr sq
    refine ⟨v/(m.gcd f : ℚ), ?_⟩
    rw [div_mul_div_comm, ← h, eq_div_iff (by positivity), ← Nat.cast_mul,
      ← Nat.cast_mul]
    have e : a*b*(m.gcd f*m.gcd f) = m*f := by
      calc
        _ = (a*m.gcd f)*(b*m.gcd f) := by ring
        _ = m*f := by rw [← ma, ← fb]
    exact_mod_cast e
  obtain ⟨v,h⟩ := (isSquare_iff_exists_sq _).mp ss
  obtain ⟨t,ta⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd a b) by rw [gcd_eq_nat_gcd, co.gcd_eq_one]; exact isUnit_one) h
  obtain ⟨u,ub⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd b a) by rw [gcd_eq_nat_gcd, co.symm.gcd_eq_one]; exact isUnit_one)
    ((mul_comm b a).trans h)
  exact ⟨t,u, by rw [← ta, mul_comm,← ma], by rw [← ub, mul_comm,← fb]⟩

theorem square_of_mul {x : ℚ} {a b t : ℕ} (bp : 0 < b) (ratio : x = a / (b:ℚ))
    (e : a*b=t^2) : IsSquare x := by
  refine ⟨t / (b : ℚ), ?_⟩
  rw [ratio]
  field_simp
  simpa only [sq] using (show (a:ℚ)*b=t^2 by exact_mod_cast e)

end PairSingular.Curve
