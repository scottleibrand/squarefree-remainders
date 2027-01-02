import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open MeasureTheory Set
noncomputable section

/-- Open target for issue #2. Each v a is a binary column of length k. -/
def BinaryPivotBound : Prop :=
  ∀ (k r : ℕ) (v : Fin r → Fin k → ℝ),
    (∀ a j, v a j = 0 ∨ v a j = 1) →
    LinearIndependent ℝ v →
    ∀ F : Fin r → ℝ → ℝ,
    (∀ a, Measurable (F a)) →
    (∀ a t, 0 ≤ F a t) →
    (∀ a, IntegrableOn (F a) (Icc (-(4 * k : ℝ)) (4 * k))) →
    let box := Icc (fun _ : Fin k => (-4 : ℝ)) (fun _ => 4)
    let G := fun u : Fin k → ℝ => ∏ a, F a (∑ j, u j * v a j)
    IntegrableOn G box ∧
      (∫ u in box, G u) ≤
        (8 : ℝ) ^ (k - r) *
        ∏ a, ∫ t in Icc (-(4 * k : ℝ)) (4 * k), F a t

/-- The rank-zero normalization, including the zero-dimensional cube. -/
theorem emptyPivotIntegral (k : ℕ) :
    (∫ _ in Icc (fun _ : Fin k => (-4 : ℝ)) (fun _ => 4), (1 : ℝ)) = (8 : ℝ)^k := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Real.volume_Icc_pi_toReal (by intro i; norm_num)]
  norm_num

/-- The determinant of an invertible binary minor need not have absolute value one. -/
theorem binaryMinorExample :
    (!![1, 1, 0; 1, 0, 1; 0, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ).det = -2 := by
  norm_num [Matrix.det_fin_three]

#print axioms emptyPivotIntegral
#print axioms binaryMinorExample
