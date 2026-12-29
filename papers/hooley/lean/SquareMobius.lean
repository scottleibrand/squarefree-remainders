import Four

/- Exact reduction of the squared divisor count to Applied's fourfold
   convolution by Möbius inversion on squares. -/
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section
namespace DivisorMean

def sqMu : ArithmeticFunction ℝ :=
  ⟨fun n => if n.sqrt ^ 2 = n then (μ n.sqrt : ℝ) else 0, by simp⟩

@[simp] theorem sqMu_sq (n : ℕ) : sqMu (n^2) = μ n := by
  simp [sqMu, Nat.sqrt_eq']

lemma sqMu_zero {n : ℕ} (h : ∀ k, k^2 ≠ n) : sqMu n = 0 := by
  simp [sqMu,h]

theorem sqMu_mult : sqMu.IsMultiplicative := by
  refine ⟨by simpa using sqMu_sq 1,?_⟩
  intro m n cop
  by_cases h : ∃ k : ℕ, k^2 = m*n
  · obtain ⟨k,hk⟩ := h
    rw [sq] at hk
    have em : (k.gcd m)^2 = m := by
      rw [sq]; exact Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul cop hk
    have en : (k.gcd n)^2 = n := by
      rw [sq]; exact Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul cop.symm (hk.trans (mul_comm _ _))
    have co : (k.gcd m).Coprime (k.gcd n) :=
      Nat.Coprime.of_dvd (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..) cop
    -- Replace the inputs with the two square roots simultaneously.
    have go (a b : ℕ) (hab : a.Coprime b) :
        sqMu (a^2*b^2) = sqMu (a^2)*sqMu (b^2) := by
      rw [← mul_pow, sqMu_sq, sqMu_sq, sqMu_sq,
        isMultiplicative_moebius.map_mul_of_coprime hab,Int.cast_mul]
    simpa only [em,en] using go (k.gcd m) (k.gcd n) co
  · rw [sqMu_zero (not_exists.mp h)]
    by_cases hm : ∃ a : ℕ, a^2 = m
    · obtain ⟨a,rfl⟩ := hm
      have hn (b : ℕ) : b^2 ≠ n := by
        rintro rfl
        exact h ⟨a*b,mul_pow ..⟩
      rw [sqMu_zero hn,mul_zero]
    · rw [sqMu_zero (not_exists.mp hm),zero_mul]

theorem sqMu_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sqMu (p^k) = (if k = 0 then 1 else 0) - (if k = 2 then 1 else 0) := by
  by_cases h : ∃ a : ℕ, a^2 = p^k
  · obtain ⟨a,e⟩ := h
    have dv : a ∣ p^k := e ▸ dvd_pow_self a (by decide : (2:ℕ) ≠ 0)
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp dv
    have ik : i*2 = k := Nat.pow_right_injective hp.two_le ((pow_mul p i 2).trans e)
    subst k
    rw [pow_mul,sqMu_sq]
    by_cases i0 : i = 0
    · simp [i0]
    rw [moebius_apply_prime_pow hp i0]
    by_cases i1 : i = 1
    · simp [i1]
    simp [show i*2 ≠ 2 by omega,i0,i1]
  · have k0 : k ≠ 0 := fun e => h ⟨1,by simp [e]⟩
    have k2 : k ≠ 2 := fun e => h ⟨p,by rw [e]⟩
    simp [sqMu_zero (not_exists.mp h),k0,k2]

#print axioms sqMu_mult
#print axioms sqMu_prime_pow

end DivisorMean
