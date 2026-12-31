import ArcKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrate the two uniform certificates on the actual interval.
These are error bounds on whole integrals, with no quadrature oracle. -/
noncomputable section
open Real Set MeasureTheory
namespace AiryODE.Arc
open Poly AiryODE.Arc.Data
variable {R x y : ℝ}

def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ t in (3:ℝ)/2..x, f t

theorem span_base : (3:ℝ)/2 ∈ span := ⟨le_rfl,by norm_num⟩
theorem span_anchor : anchor ∈ span := ⟨anchor_low.le,by linarith [anchor_high]⟩

theorem between (a : x ∈ span) (b : y ∈ span) : uIcc x y ⊆ span :=
  Icc_subset_Icc (le_min a.1 b.1) (max_le a.2 b.2)

theorem den_pos (a : x ∈ span) : 0 < den x := lt_of_lt_of_le (by norm_num) (range_den a).1

theorem shape_cont : ContinuousOn shape span :=
  fun _ h => (dx h).continuousAt.continuousWithinAt

theorem den_cont : ContinuousOn den span :=
  (continuousOn_id.sub continuousOn_const).mul shape_cont

theorem reciprocal_cont : ContinuousOn reciprocal span :=
  continuousOn_const.div den_cont (fun _ h => (den_pos h).ne')

theorem density_cont : ContinuousOn density span := by
  have u : ContinuousOn (fun x => 1/(2*(x*den x)^2)) span := by
    refine continuousOn_const.div (continuousOn_const.mul ((continuousOn_id.mul den_cont).pow 2)) ?_
    intro t h
    have p := (span_pos h).1
    have v := den_pos h
    change 2*(t*den t)^2 ≠ 0
    positivity
  exact u.rpow_const (fun _ _ => Or.inr (by positivity))

theorem quad {f : ℝ → ℝ} {p : Poly} (c : ContinuousOn f span)
    (e : ∀ t ∈ Icc (0:ℝ) 1, |approx (jet p) q t - f (point t)| ≤ R) :
    |width*(approx p q 1-approx p q 0) - primitive f anchor| ≤ width*R := by
  have u : Continuous (approx (jet p) q) := continuous_iff_continuousAt.mpr
    fun t => (deriv _ t q).continuousAt
  have i := u.intervalIntegrable (μ := volume) 0 1
  have j : IntervalIntegrable (fun t => f (point t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact c.comp (continuous_iff_continuousAt.mpr
      (fun y => (dpoint y).continuousAt)).continuousOn (fun _ h => point_span h)
  have a := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => approx (jet p) q t - f (point t)) (a := 0) (b := 1)
    (C := R) (by
      intro t h
      rw [Real.norm_eq_abs]
      apply e
      rw [uIoc_of_le zero_le_one] at h
      exact Ioc_subset_Icc_self h)
  have b : (∫ t in (0:ℝ)..1, f (point t)) = width⁻¹ * primitive f anchor := by
    unfold point primitive
    rw [intervalIntegral.integral_comp_add_mul f width_pos.ne',smul_eq_mul,
        mul_zero,add_zero,mul_one,anchor]
  rw [intervalIntegral.integral_sub i j,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => deriv p t q) i,b,Real.norm_eq_abs,sub_zero,abs_one,mul_one] at a
  have r := mul_le_mul_of_nonneg_left a width_pos.le
  rwa [← abs_of_pos width_pos,← abs_mul,abs_of_pos width_pos,mul_sub,
    mul_inv_cancel_left₀ width_pos.ne'] at r

theorem area_anchor : Band (primitive reciprocal anchor)
    123292349758672654497077025 123292349758672654497077582 := by
  have e := quad reciprocal_cont (fun _ h => area_error h)
  rw [approx_one _ _ _ iEnd] at e
  have z : approx I q 0 = 0 := by rw [I,approx_zero];norm_num
  rw [z,abs_le] at e
  norm_num [Band,num,width,scale,q,eps] at e ⊢
  constructor <;> linarith only [e.1,e.2]

theorem price_anchor : Band (primitive density anchor)
    60758469881071300239816638 60758469881071300239865274 := by
  have e := quad density_cont (fun _ h => price_error h)
  rw [approx_one _ _ _ pEnd] at e
  have z : approx P q 0 = 0 := by rw [P,approx_zero];norm_num
  rw [z,abs_le] at e
  norm_num [Band,num,width,scale,q,eps] at e ⊢
  constructor <;> linarith only [e.1,e.2]

theorem price_move (h : x ∈ span) :
    |primitive density x - primitive density anchor| ≤ 2 * |x-anchor| := by
  have a := (density_cont.mono (between span_base span_anchor)).intervalIntegrable (μ := volume)
  have b := (density_cont.mono (between span_anchor h)).intervalIntegrable (μ := volume)
  unfold primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals a b,add_sub_cancel_left,
    ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have e := between span_anchor h (uIoc_subset_uIcc ht)
  obtain ⟨p,v,_⟩ := amp_eq (range_mass e).1
  rw [Real.norm_eq_abs,density,abs_of_pos p]
  exact v

#print axioms quad
#print axioms area_anchor
#print axioms price_anchor
#print axioms price_move
end AiryODE.Arc
