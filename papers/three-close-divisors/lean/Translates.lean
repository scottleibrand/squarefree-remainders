import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
namespace Cluster
open MeasureTheory
open scoped ENNReal
noncomputable def flag (S : Set ℝ) := S.indicator (fun _ => (1:ℝ≥0∞))

theorem area (S : Set ℝ) (h : MeasurableSet S) :
    ∫⁻ x, flag S x = volume S := by
  simp [flag, lintegral_indicator h]

/-- Tonelli identity for the overlap of two translated profiles. -/
theorem correlation (A B : Set ℝ) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (∫⁻ y, ∫⁻ x, flag A x * flag B (y+x)) = volume A * volume B := by
  have ma : Measurable (flag A) := measurable_const.indicator ha
  have mb : Measurable (flag B) := measurable_const.indicator hb
  rw [lintegral_lintegral_swap]
  · have inner (x : ℝ) : (∫⁻ y, flag A x * flag B (y+x)) = flag A x * volume B := by
      have hm : Measurable (fun y => flag B (y+x)) := mb.comp (measurable_id.add measurable_const)
      rw [lintegral_const_mul _ hm]
      rw [lintegral_add_right_eq_self, area B hb]
    simp_rw [inner]
    rw [lintegral_mul_const _ ma, area A ha]
  · exact ((ma.comp measurable_snd).mul
      (mb.comp (measurable_fst.add measurable_snd))).aemeasurable

/-- Difference test. For each y in a central subinterval J, y+S fits in I.
The integral covers all ordered pairs in the bin I. -/
theorem fresh (I J S : Set ℝ) (hj : MeasurableSet J) (hs : MeasurableSet S)
    (sub : J ⊆ I) (fits : ∀ y ∈ J, ∀ z ∈ S, y+z ∈ I) :
    volume J * volume S ≤ ∫⁻ y, ∫⁻ x, flag I y * (flag I x * flag S (x-y)) := by
  rw [← area J hj, ← lintegral_mul_const _ (show Measurable (flag J) from
    measurable_const.indicator hj)]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ J
  · have eq : volume S = ∫⁻ x, flag S (x-y) := by
      rw [lintegral_sub_right_eq_self, area S hs]
    have hm : Measurable (fun x => flag S (x-y)) := (show Measurable (flag S) from measurable_const.indicator hs).comp (measurable_id.sub measurable_const)
    dsimp only
    rw [eq, ← lintegral_const_mul _ hm]
    apply lintegral_mono
    intro x
    by_cases hx : x-y ∈ S
    · have hxi := fits y hy (x-y) hx
      rw [show y+(x-y)=x by ring] at hxi
      simp [flag,hy,sub hy,hxi]
    · simp [flag,hx]
  · simp [flag,hy]

/-- Relative overlap controls the logarithmic loss at an insertion. -/
theorem logLoss (a b c : ℝ) (pos : 0 < a) (cp : 0 ≤ c) (inc : a ≤ b) (cover : 3*a ≤ b+c) :
    Real.log (3*a/b) ≤ c/a := by
  have bp := pos.trans_le inc
  apply (Real.log_le_sub_one_of_pos (by positivity : 0 < 3*a/b)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ bp]
  have mul := mul_le_mul_of_nonneg_left inc (div_nonneg cp pos.le)
  rw [div_mul_cancel₀ _ pos.ne'] at mul
  linarith
end Cluster
