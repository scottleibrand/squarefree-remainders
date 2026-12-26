import PairCertificateHeight
import PairCertificateWitness

/-! The resultant of the reduced numerator and its derivative
is small enough that very few primes in one interval divide it.
All powers in this file are crude absolute constants. -/
namespace PairCertificate
open Polynomial Finset
open scoped Classical
noncomputable section
variable {F G : Polynomial ℤ} {B i V v e l : ℕ} {z : ℤ}

lemma entries (base : 8 ≤ B) (sf : small B F 14) (dg : F.natDegree ≤ 6)
    (i j : Fin (F.natDegree+6)) :
    |sylvester F F.derivative F.natDegree 6 i j| ≤ (B:ℤ)^15 := by
  rw [sylvester, Matrix.of_apply]
  refine j.addCases ?_ ?_
  · intro t
    rw [Fin.addCases_left]
    split
    · rename_i m
      obtain ⟨l,h⟩ := m
      rw [coeff_derivative,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ ((i.val-t.val:ℕ):ℤ)+1),
        show (15:ℕ) = 14+1 by decide,pow_succ]
      exact mul_le_mul (sf _ (by omega)) (by omega) (by positivity) (by positivity)
    rw [abs_zero]
    positivity
  · intro t
    rw [Fin.addCases_right]
    split
    · rename_i m
      obtain ⟨l,h⟩ := m
      exact relax base sf (by decide : 14 ≤ 15) _ (by omega)
    rw [abs_zero]
    positivity

lemma arithmetic (base : 8 ≤ B) (m : ℕ) (h : m ≤ 12) :
    m.factorial • ((B:ℤ)^15)^m ≤ (B:ℤ)^190 := by
  have bn : 1 ≤ (B:ℤ) := by omega
  have bound : m.factorial ≤ 8^10 :=
    (Nat.factorial_le h).trans (by decide)
  have q : (m.factorial:ℤ) ≤ (B:ℤ)^10 := by
    exact_mod_cast bound.trans (Nat.pow_le_pow_left base 10)
  rw [nsmul_eq_mul,← pow_mul]
  apply (mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ (B:ℤ)^(15*m))).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ bn (by omega)

theorem bound (base : 8 ≤ B) (sf : small B F 14) (dg : F.natDegree ≤ 6) :
    (witness F).natAbs ≤ B^190 := by
  have h := Matrix.det_le (abv:=AbsoluteValue.abs) (entries base sf dg)
  rw [AbsoluteValue.abs_apply,Fintype.card_fin] at h
  have r : |witness F| ≤ (B:ℤ)^190 := h.trans (arithmetic base _ (by omega))
  exact_mod_cast (by rw [Int.natCast_natAbs];exact r : ((witness F).natAbs:ℤ) ≤ (B:ℤ)^190)

#print axioms bound
end
end PairCertificate
