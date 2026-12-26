import PairCurveParts

/-! Integer Bézout certificates bound all cancellation in the quartic.
They cost a slightly larger endpoint in the finite check, in return
for avoiding separate arguments at the bad primes. -/
namespace PairSingular.Curve

def top (a b : ℕ) : ℕ := ((a:ℤ)^2-9*(b:ℤ)^2).natAbs^2
def bot (a b : ℕ) : ℕ := 4*a*b*(a^2+3*a*b+9*b^2)

theorem cast_top (a b : ℕ) : (top a b:ℤ) = ((a:ℤ)^2-9*(b:ℤ)^2)^2 := by
  rw [top,Nat.cast_pow,Int.natAbs_sq]

private theorem certificates {a b k : ℤ} (n : k ∣ (a^2-9*b^2)^2)
    (d : k ∣ 4*a*b*(a^2+3*a*b+9*b^2)) : k ∣ 4*a^7 ∧ k ∣ 2916*b^7 := by
  constructor
  · have h := dvd_add (dvd_mul_of_dvd_right n (36*b^2*a+8*b*a^2+4*a^3))
      (dvd_mul_of_dvd_right d (-81*b^3+9*b^2*a+15*b*a^2-2*a^3))
    convert h using 1
    ring
  · have h := dvd_add (dvd_mul_of_dvd_right n (4*a^2*b+8*a*b^2+36*b^3))
      (dvd_mul_of_dvd_right d (-a^3+a^2*b+15*a*b^2-18*b^3))
    convert h using 1
    ring

theorem cancellation {a b k : ℕ} (co : a.Coprime b) (n : k ∣ top a b)
    (d : k ∣ bot a b) : k ≤ 2916 := by
  rw [← Int.ofNat_dvd,cast_top] at n
  rw [← Int.ofNat_dvd,bot] at d
  push_cast at d
  obtain ⟨ha,hb⟩ := certificates n d
  have da : k ∣ 4*a^7 := by exact_mod_cast ha
  have db : k ∣ 2916*b^7 := by exact_mod_cast hb
  have dd : k ∣ Nat.gcd (2916*a^7) (2916*b^7) :=
    Nat.dvd_gcd (da.trans ⟨729,by ring⟩) db
  rw [Nat.gcd_mul_left, ((co.pow_left 7).pow_right 7).gcd_eq_one, mul_one] at dd
  exact Nat.le_of_dvd (by decide) dd

theorem growth (a b : ℕ) : max a b ^ 4 ≤ top a b + bot a b := by
  have e : a^4+b^4 ≤ top a b + bot a b := by
    zify
    rw [cast_top,bot]
    push_cast
    let u := (a:ℤ)
    let v := (b:ℤ)
    have pu : 0 ≤ u := Int.natCast_nonneg _
    have pv : 0 ≤ v := Int.natCast_nonneg _
    have q : 0 ≤ 4*u*v*(u-v)^2+2*u^2*v^2+32*u*v^3+80*v^4 := by positivity
    unfold u v at q
    linarith only [q]
  rcases le_total a b with h|h
  · rw [max_eq_right h]
    exact (Nat.le_add_left _ _).trans e
  · rw [max_eq_left h]
    exact (Nat.le_add_right _ _).trans e

end PairSingular.Curve
