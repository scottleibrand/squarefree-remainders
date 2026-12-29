import Rigidity.StationaryWitness
namespace Rigidity
open MeasureTheory Finset Real Filter
open scoped CompactlySupported Topology ENNReal Classical
noncomputable section
variable {X : Type} [MetricSpace X] [CompactSpace X]
  {T : Bool → C(X,X)} {r : Bool → C(X,ℝ)} {d : ℝ}
variable [MeasurableSpace X] [BorelSpace X]


theorem var_integrable {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℝ}
    (h : Continuous f) : Integrable f ν :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

namespace VarDual
variable (D : VarDual T r d)

def ν := D.μ true + D.μ false

instance νfinite : IsFiniteMeasure D.ν := by unfold ν; infer_instance

theorem ν_integral (u : C(X,ℝ)) :
    (∫ x, u x ∂D.ν) = ∑ i, ∫ x, u x ∂D.μ i := by
  rw [ν,Fintype.sum_bool]
  exact integral_add_measure (var_integrable u.continuous) (var_integrable u.continuous)

instance νprob : IsProbabilityMeasure D.ν := by
  have h : (∫ x, (1:ℝ) ∂D.ν) = 1 :=
    (D.ν_integral 1).trans ((D.representation 1).symm.trans D.unit)
  refine ⟨?_⟩
  simpa [integral_const,measureReal_def,ENNReal.toReal_eq_one_iff] using h

theorem balance (hr : ∀ i x, 0 < r i x) :
    D.ν = ∑ i, (D.μ i).map (T i) := by
  rw [Fintype.sum_bool]
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  let u := g.toContinuousMap
  have he := D.drift hr u
  rw [D.representation] at he
  have h (i) : (∫ x, varDrift T u i x ∂D.μ i) =
      (∫ x, u x ∂D.μ i) - ∫ x, u x ∂(D.μ i).map (T i) := by
    rw [integral_map (T i).continuous.measurable.aemeasurable u.continuous.aestronglyMeasurable]
    exact integral_sub (var_integrable u.continuous)
      (var_integrable (u.continuous.comp (T i).continuous))
  simp only [h,sum_sub_distrib] at he
  change (∫ x, u x ∂D.ν) = ∫ x, u x ∂((D.μ true).map (T true) + (D.μ false).map (T false))
  rw [D.ν_integral,sub_eq_zero.mp he,Fintype.sum_bool]
  symm
  exact integral_add_measure (var_integrable u.continuous) (var_integrable u.continuous)

theorem ac (i) : D.μ i ≪ D.ν := by
  apply Measure.absolutelyContinuous_of_le
  cases i
  · exact Measure.le_add_left le_rfl
  exact Measure.le_add_right le_rfl

def density (i : Bool) (x : X) := ((D.μ i).rnDeriv D.ν x).toReal

theorem density_measurable (i) : Measurable (D.density i) :=
  ((D.μ i).measurable_rnDeriv D.ν).ennreal_toReal

theorem density_ae : ∀ᵐ x ∂D.ν, ∑ i, D.density i x = 1 := by
  have he : (D.μ true).rnDeriv D.ν + (D.μ false).rnDeriv D.ν =ᵐ[D.ν] fun _ => 1 :=
    (Measure.rnDeriv_add _ _ D.ν).symm.trans D.ν.rnDeriv_self
  filter_upwards [he,Measure.rnDeriv_lt_top (D.μ true) D.ν,
    Measure.rnDeriv_lt_top (D.μ false) D.ν] with x hx ht hf
  rw [Fintype.sum_bool,density,density,←ENNReal.toReal_add ht.ne hf.ne]
  rw [Pi.add_apply] at hx
  rw [hx,ENNReal.toReal_one]

def q (i : Bool) (x : X) := if ∑ j, D.density j x = 1 then D.density i x else 1/2

theorem q_measurable (i) : Measurable (D.q i) := by
  refine Measurable.ite ?_ (D.density_measurable i) measurable_const
  exact measurableSet_eq_fun (Finset.measurable_sum _ (fun j _ => D.density_measurable j))
    measurable_const

theorem q_nonneg (i) (x) : 0 ≤ D.q i x := by
  unfold q density
  split <;> positivity

theorem q_total (x) : ∑ i, D.q i x = 1 := by
  by_cases h : ∑ j, D.density j x = 1
  · simpa only [q,ite_eq_left h] using h
  simp only [q,ite_eq_right h]
  rw [Fintype.sum_bool]
  norm_num

theorem q_ae (i) : D.q i =ᵐ[D.ν] D.density i := by
  filter_upwards [D.density_ae] with x hx
  exact ite_eq_left hx

theorem q_density (i) : D.ν.withDensity (fun x => ENNReal.ofReal (D.q i x)) = D.μ i := by
  refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq _ _ (D.ac i))
  filter_upwards [D.q_ae i,Measure.rnDeriv_lt_top (D.μ i) D.ν] with x h ht
  exact (congrArg ENNReal.ofReal h).trans (ENNReal.ofReal_toReal ht.ne)

def law (hr : ∀ i x, 0 < r i x) : StationaryLaw T where
  ν := D.ν
  prob := D.νprob
  q := D.q
  measurable := D.q_measurable
  nonneg := D.q_nonneg
  total := D.q_total
  balance := by simp only [D.q_density]; exact D.balance hr

end VarDual

end
end Rigidity
