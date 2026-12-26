import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Use a padded second degree to handle constant polynomials.
The resultant is a single integer divisible by every prime with
a multiple root. The bound on its size is proved separately. -/
namespace PairCertificate
open Polynomial Finset
open scoped Classical
noncomputable section
variable {F G : Polynomial ℤ} {B i V v e l : ℕ} {z : ℤ}

abbrev FieldQ := AlgebraicClosure ℚ

def witness (F : Polynomial ℤ) : ℤ := F.resultant F.derivative F.natDegree 6

lemma deg (small : F.natDegree ≤ 6) : F.derivative.natDegree ≤ 6 :=
  (natDegree_derivative_le F).trans (by omega)

lemma forced (small : F.natDegree ≤ 6)
    (root : (v:ℤ) ∣ F.eval z) (mult : (v:ℤ) ∣ F.derivative.eval z) :
    v ∣ (witness F).natAbs := by
  obtain ⟨a,b,_,_,eq⟩ := exists_mul_add_mul_eq_C_resultant F _ le_rfl
    (deg small) (Or.inr (by decide))
  have id := congrArg (eval z) eq
  rw [eval_add,eval_mul,eval_mul,eval_C] at id
  have h : (v:ℤ) ∣ witness F := by
    rw [witness,← id]
    exact dvd_add (dvd_mul_of_dvd_left root _) (dvd_mul_of_dvd_left mult _)
  simpa using Int.natAbs_dvd_natAbs.mpr h

lemma nonzero (small : F.natDegree ≤ 6)
    (simple : ∀ a : FieldQ, aeval a F = 0 → aeval a F.derivative ≠ 0) :
    witness F ≠ 0 := by
  let f := F.map (algebraMap ℤ ℚ)
  let g := F.derivative.map (algebraMap ℤ ℚ)
  have inj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  have df : f.natDegree = F.natDegree := natDegree_map_eq_of_injective inj F
  have dg : g.natDegree ≤ 6 := (natDegree_map_eq_of_injective inj F.derivative).trans_le
    (deg small)
  have fn : f ≠ 0 := by
    intro zero
    have e : F = 0 := (map_injective (algebraMap ℤ ℚ) inj) (by rw [Polynomial.map_zero];exact zero)
    subst F
    simpa using simple 0 (by simp)
  have cop : IsCoprime f g := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ FieldQ]
    intro a
    unfold f g
    rw [aeval_map_algebraMap,aeval_map_algebraMap]
    exact or_iff_not_imp_left.mpr fun no => simple a (not_not.mp no)
  have ne := mul_ne_zero (pow_ne_zero (6-g.natDegree) (leadingCoeff_ne_zero.mpr fn))
    (resultant_ne_zero f g cop)
  rw [← coeff_natDegree,← resultant_add_right_deg _ _ _ _ _ le_rfl,
    Nat.add_sub_of_le dg,df] at ne
  unfold f g at ne
  rw [resultant_map_map] at ne
  exact fun zero => ne ((congrArg (algebraMap ℤ ℚ) zero).trans (map_zero _))

#print axioms forced
#print axioms nonzero
end
end PairCertificate
