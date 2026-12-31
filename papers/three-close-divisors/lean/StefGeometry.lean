import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace StefGeom
open MeasureTheory Set Real
noncomputable def moment (Z : Set ℝ) := ∫ x in Z, x^2
noncomputable def length (Z : Set ℝ) := volume.real Z

theorem centered (a : ℝ) (ha : 0 ≤ a) :
    moment (Icc (-a) a) = 2*a^3/3 := by
  unfold moment
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
      integral_pow]
  norm_num
  ring

theorem minMoment {Z : Set ℝ} (hz : MeasurableSet Z)
    (fz : volume Z ≠ ⊤) (iz : IntegrableOn (fun x => x^2) Z) :
    (length Z)^3/12 ≤ moment Z := by
  let a := length Z / 2
  let I := Icc (-a) a
  have ha : 0 ≤ a := by unfold a length; positivity
  let F := fun x : ℝ => a^2-x^2
  have l : IntegrableOn (fun _ => a^2) Z := integrableOn_const fz
  have l' : IntegrableOn (fun _ => a^2) I := by unfold I; exact continuousOn_const.integrableOn_Icc
  have r' : IntegrableOn (fun x => x^2) I :=
    (continuous_id.pow 2).continuousOn.integrableOn_Icc
  have bound : ∀ x, Z.indicator F x ≤ I.indicator F x := by
    intro x
    by_cases hi : x ∈ I
    · rw [indicator_of_mem hi]
      have hx := mem_Icc.mp hi
      by_cases h : x ∈ Z
      · rw [indicator_of_mem h]
      rw [indicator_of_notMem h]
      unfold F
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]
    rw [indicator_of_notMem hi]
    by_cases h : x ∈ Z
    · rw [indicator_of_mem h]
      unfold F
      simp only [I,mem_Icc,not_and] at hi
      by_cases hh : -a ≤ x
      · nlinarith [hi hh]
      · nlinarith
    rw [indicator_of_notMem h]
  have hI : MeasurableSet I := measurableSet_Icc
  have c := integral_mono ((integrable_indicator_iff hz).mpr (l.sub iz))
    ((integrable_indicator_iff hI).mpr (l'.sub r')) bound
  rw [integral_indicator hz,integral_indicator hI] at c
  simp only [Pi.sub_apply] at c
  rw [integral_sub l iz, integral_sub l' r',setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul] at c
  have len : volume.real I = length Z := by
    unfold I; rw [volume_real_Icc,max_eq_left (by linarith)]
    unfold a; ring
  rw [len] at c
  change length Z*a^2 - moment Z ≤ length Z*a^2 - moment I at c
  rw [show moment I = _ from centered a ha] at c
  unfold a at c
  linarith

/-- Use a uniform signed label in [-t,t]. For symmetric Z this is exactly
the original hit probability. -/
theorem hit {Z : Set ℝ} (hz : MeasurableSet Z)
    (fz : volume Z ≠ ⊤) (iz : IntegrableOn (fun x => x^2) Z)
    (t : ℝ) (ht : 0 < t) :
    length Z / t - moment Z/t^3 ≤ 2*(length (Z ∩ Icc (-t) t)/(2*t)) := by
  let S := Z ∩ Icc (-t) t
  have hS := hz.inter (measurableSet_Icc (a:=-t) (b:=t))
  have fs : volume S ≠ ⊤ := ne_of_lt ((measure_mono (show S ⊆ Z from inter_subset_left)).trans_lt (lt_top_iff_ne_top.mpr fz))
  let f := fun _ : ℝ => t^2
  have l : IntegrableOn f Z := integrableOn_const fz
  have r : IntegrableOn f S := integrableOn_const fs
  have h : ∀ x, Z.indicator (fun x => t^2-x^2) x ≤ S.indicator f x := by
    intro x
    by_cases hx : x ∈ Z
    · rw [indicator_of_mem hx]
      by_cases hy : x ∈ S
      · rw [indicator_of_mem hy]; unfold f; nlinarith
      rw [indicator_of_notMem hy]
      simp only [S,mem_inter_iff,hx,true_and,mem_Icc,not_and] at hy
      by_cases hh : -t ≤ x
      · nlinarith [hy hh]
      · nlinarith
    rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ S from fun e => hx e.1)]
  have c := integral_mono ((integrable_indicator_iff hz).mpr (l.sub iz))
    ((integrable_indicator_iff hS).mpr r) h
  rw [integral_indicator hz, integral_indicator hS] at c
  simp only [Pi.sub_apply] at c
  rw [integral_sub l iz] at c
  unfold f at c
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at c
  unfold length moment
  field_simp
  linarith
end StefGeom
#print axioms StefGeom.minMoment
#print axioms StefGeom.hit
