import PairStepSlope
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Polynomial.Div

/-! Kill m low powers of the local parameter by linear algebra. The
coefficient of each such power has fewer than I+S+3m possible terms. -/
namespace PairStep
open Polynomial Finset
variable {K : Type*} [Field K]

private theorem vanish {ι : Type*} [Fintype ι] {m L : ℕ} (F : ι → K[X][X])
    (hi : ∀ i k, k < m → ((F i).coeff k).natDegree < L)
    (room : m*L < Fintype.card ι) :
    ∃ w : ι → K, w ≠ 0 ∧ X^m ∣ combine F (fun i => C (w i)) := by
  let A : ι → Fin m × Fin L → K := fun i u => ((F i).coeff u.1.val).coeff u.2.val
  have dep : ¬ LinearIndependent K A := by
    intro h
    have le := h.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at le
    exact Nat.not_lt_of_ge le room
  obtain ⟨w, eq, i, nz⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨w, fun h => nz (congrFun h i), X_pow_dvd_iff.mpr ?_⟩
  intro k hk
  ext j
  simp only [combine, finsetSum_coeff, coeff_C_mul, coeff_zero]
  by_cases hj : j < L
  · have h := congrFun eq (⟨k,hk⟩,⟨j,hj⟩)
    simpa only [sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, A] using h
  · apply sum_eq_zero
    intro b _
    rw [coeff_eq_zero_of_natDegree_lt ((hi b k hk).trans_le (le_of_not_gt hj)), mul_zero]

theorem choose {m I p q S : ℕ} (hq : q = I*p)
    (room : m * (I+S+3*m) < q*S) (n : ℕ) (c b : K) :
    ∃ w : Index I p S → K, w ≠ 0 ∧ X^m ∣ combine (nearby n q c b) (fun i => C (w i)) := by
  refine vanish (L := I+S+3*m) _ ?_ ?_
  · intro i k hk
    exact (nearby_degree n q c b i k).trans_lt (by omega)
  · simpa [Index, hq, Nat.mul_assoc] using room

#print axioms PairStep.choose
end PairStep
