import BranchValue
import Balance
import LogEquality

/-! The exact transition law on the original measurable state space.
The deficit is nonnegative pointwise. At a maximum its integral is
zero, so equality holds almost everywhere. -/
namespace Ties.Link
open MeasureTheory Filter Finset Real Rigidity
noncomputable section

scoped instance priceMetric : MetricSpace PriceSpace :=
  TopologicalSpace.metrizableSpaceMetric PriceSpace
scoped instance priceMeas : MeasurableSpace PriceSpace := borel PriceSpace
scoped instance priceBorel : BorelSpace PriceSpace := ⟨rfl⟩

abbrev Law := StationaryLaw priceChild
variable (P : Law)

def predicted (x : PriceSpace) (i : Bool) :=
  (priceRatio i x)^(-blockExponent) * capacity (priceChild i x) / capacity x

lemma predicted_pos (x : PriceSpace) (i) : 0 < predicted x i :=
  div_pos (mul_pos (rpow_pos_of_pos (step_pos _ _) _) (cap_pos _)) (cap_pos _)

lemma predicted_total (x : PriceSpace) : ∑ i, predicted x i ≤ 1 := by
  rw [show (∑ i, predicted x i) =
    (∑ i, (priceRatio i x)^(-blockExponent) * capacity (priceChild i x)) / capacity x from
    (sum_div _ _ _).symm,div_le_iff₀ (cap_pos _),one_mul]
  exact superharmonic x

def logValue (x : PriceSpace) := log (capacity x)

lemma logValue_meas : Measurable logValue := cap_measurable.log
lemma logValue_bound (x : PriceSpace) : ‖logValue x‖ ≤ log frontierCap := by
  rw [logValue,Real.norm_eq_abs,abs_of_nonneg (log_nonneg (cap_bound x).1)]
  exact log_le_log (cap_pos _) (cap_bound x).2

def errorAt (x : PriceSpace) :=
  P.mix (varWeight step_pos blockExponent) x + logValue x -
    (P.pointH x + advance P logValue x)

lemma error_identity (x : PriceSpace) :
    errorAt P x = deficit (fun i => P.q i x) (predicted x) := by
  have e : logValue x = ∑ i, P.q i x * logValue x := by rw [←sum_mul,P.total,one_mul]
  unfold errorAt
  rw [e]
  simp only [StationaryLaw.mix,StationaryLaw.pointH,advance,
    ←sum_add_distrib,←sum_sub_distrib,deficit]
  refine sum_congr rfl fun i _ => ?_
  change P.q i x * (blockExponent * log (priceRatio i x)) + P.q i x * logValue x -
    (-(P.q i x * log (P.q i x)) + P.q i x * logValue (priceChild i x)) = _
  rw [predicted,log_div (mul_pos (rpow_pos_of_pos (step_pos i x) _) (cap_pos _)).ne'
      (cap_pos _).ne',log_mul (rpow_pos_of_pos (step_pos i x) _).ne' (cap_pos _).ne',
    log_rpow (step_pos _ _)]
  unfold logValue
  ring

lemma error_exact (x : PriceSpace) :
    0 ≤ errorAt P x ∧ (errorAt P x = 0 → ∀ i, P.q i x = predicted x i) := by
  rw [error_identity]
  exact exact_probabilities _ _ (fun i => P.nonneg i x) (P.total x)
    (predicted_pos x) (predicted_total x)

theorem law_exists :
    IsGreatest (Set.range fun P : Law => P.ratio priceRatio) blockExponent := by
  obtain ⟨z,hz,_⟩ := rate_theorem
  rw [exponent hz]
  have e (i x) := (priceRatio_bounds i x).1
  exact stationary_maximum e ((price_bounds hz).test e)

theorem transitions (h : P.ratio priceRatio = blockExponent) :
    ∀ᵐ x ∂P.ν, ∀ i, P.q i x = predicted x i := by
  have hx : Integrable (fun x => P.mix (varWeight step_pos blockExponent) x + logValue x) P.ν :=
    (P.mix_int (varWeight step_pos blockExponent)).add
      (integrable_test logValue_meas logValue_bound P.ν)
  have hy : Integrable (fun x => P.pointH x + advance P logValue x) P.ν :=
    P.pointH_int.add (advance_integrable P logValue_meas logValue_bound)
  have g := (div_eq_iff (P.cost_pos (fun i x => (priceRatio_bounds i x).1)).ne').mp h
  have m : (∫ x, errorAt P x ∂P.ν) = 0 := by
    unfold errorAt
    rw [integral_sub hx hy,integral_add (P.mix_int _) (integrable_test logValue_meas logValue_bound _),
      integral_add P.pointH_int (advance_integrable P logValue_meas logValue_bound),
      advance_eq P logValue_meas logValue_bound]
    change P.expected (varWeight step_pos blockExponent) + _ - (P.entropy + _) = _
    rw [P.expected_weight,g]
    ring
  have v : errorAt P =ᵐ[P.ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => (error_exact P x).1) (hx.sub hy)).mp m
  filter_upwards [v] with x t
  exact (error_exact P x).2 t

#print axioms Ties.Link.error_exact
#print axioms Ties.Link.law_exists
#print axioms Ties.Link.transitions
end
end Ties.Link
