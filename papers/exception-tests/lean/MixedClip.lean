import TwinLine

/-! Recover a small residual intercept. The scale of this intercept
is a divisor of N. The following lemmas work for any modulus. -/
namespace PairBound.Mixed
open Twins

variable {N W g : ℕ} {k t a b z h v : ℤ}

lemma clip (np : 0 < N) (kn : k ≠ 0) (dv : (N:ℤ) ∣ k*t)
    (le : (k*t).natAbs ≤ N*W) :
    ∃ g : ℕ, g ∣ N ∧ ∃ u : ℤ, t = g*u ∧ u.natAbs ≤ W := by
  let d := N.gcd k.natAbs
  have dp : 0 < d := Nat.gcd_pos_of_pos_left k.natAbs np
  have dn : d ∣ N := Nat.gcd_dvd_left ..
  have dk : d ∣ k.natAbs := Nat.gcd_dvd_right ..
  let g := N/d
  have en : g*d = N := Nat.div_mul_cancel dn
  have ek : k.natAbs/d*d = k.natAbs := Nat.div_mul_cancel dk
  have gn : g ∣ N := ⟨d,en.symm⟩
  have cop : Nat.Coprime g (k.natAbs/d) := Nat.coprime_div_gcd_div_gcd dp
  have dv' := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_natCast,Int.natAbs_mul] at dv'
  have gt : g ∣ t.natAbs := by
    apply cop.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_right dp
    rw [en,mul_right_comm,ek]
    exact dv'
  obtain ⟨u,e⟩ : (g:ℤ) ∣ t :=
    Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast];exact gt)
  refine ⟨g,gn,u,e,?_⟩
  rw [e,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at le
  apply Nat.le_of_mul_le_mul_left _ np
  calc
    _ = d*(g*u.natAbs) := by rw [← en];ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.le_of_dvd (Int.natAbs_pos.mpr kn) dk)).trans le

lemma units (c : IsCoprime a b) (u : IsCoprime (g:ℤ) z) (w : IsCoprime (g:ℤ) v)
    (l : b*z-a*v = t) (d : (g:ℤ) ∣ t) : IsCoprime (g:ℤ) a ∧ IsCoprime (g:ℤ) b := by
  obtain ⟨m,n,e⟩ := c
  obtain ⟨i,j,f⟩ := u
  obtain ⟨r,s,p⟩ := w
  obtain ⟨q,dq⟩ := d
  constructor
  · refine ⟨i+n*j*q,j*(m*z+n*v),?_⟩
    linear_combination f + (j*z)*e - n*j*l - n*j*dq
  refine ⟨r-m*s*q,s*(n*v+m*z),?_⟩
  linear_combination p + (s*v)*e + m*s*l + m*s*dq

lemma recover {d L P : ℤ} (u : IsCoprime d z) (a : d ∣ L+2*z)
    (b : d^3 ∣ P*L) : d^3 ∣ 8*P := by
  apply (u.pow_left.pow_right (n:=3)).dvd_of_dvd_mul_right
  have e : 8*P*z^3 = P*(L+2*z)^3 - P*L*(L^2+6*L*z+12*z^2) := by ring
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd a 3) _) (dvd_mul_of_dvd_left b _)

end PairBound.Mixed
