import PriceSpectrum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! An event whose individual-level probabilities tend to zero
almost surely has zero stationary mass. -/
namespace Ties.Link
open MeasureTheory Filter Real Rigidity
open scoped Topology Classical
noncomputable section

theorem null_from_levels (P : Law) (e : P.ratio priceRatio = blockExponent)
    {A : Set PriceSpace} (m : MeasurableSet A)
    (z : ∀ᵐ x ∂P.ν, Tendsto (fun n => travel (flag A) n x) atTop (𝓝 0)) :
    ∀ᵐ x ∂P.ν, x ∉ A := by
  have h := tendsto_integral_of_dominated_convergence
    (F:=travel (flag A)) (f:=fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (fun n => (travel_measurable (flag_meas m) n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (travel_norm (flag_unit A) n)) z
  simp only [stationary_travel P e (flag_meas m) (flag_unit A),integral_zero] at h
  have f : (∫ x, flag A x ∂P.ν) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  have k : flag A =ᵐ[P.ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => (flag_unit A x).1)
      (integrable_test (flag_meas m) (flag_norm A) P.ν)).mp f
  filter_upwards [k] with x u v
  simp [flag,v] at u

theorem avoids_countable (P : Law) (e : P.ratio priceRatio = blockExponent)
    (u : ∀ᵐ x ∂P.ν, Function.Injective (priceAt x.val))
    (A : Set PriceSpace) (a : A.Countable) :
    ∀ᵐ x ∂P.ν, ∀ y ∈ A, spectrum x ≠ spectrum y :=
  (ae_ball_iff a).mpr (fun y _ => diffuse_of_injective P e u y)

#print axioms Ties.Link.null_from_levels
#print axioms Ties.Link.avoids_countable
end
end Ties.Link
