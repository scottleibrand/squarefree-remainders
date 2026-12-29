import Rigidity.StationaryExpected
namespace Rigidity
open MeasureTheory Finset Real Filter
open scoped CompactlySupported Topology ENNReal Classical
noncomputable section
variable {X : Type} [MetricSpace X] [CompactSpace X]
  {T : Bool → C(X,X)} {r : Bool → C(X,ℝ)} {d : ℝ}
variable [MeasurableSpace X] [BorelSpace X]


theorem var_log_test {p : ℝ} (hp : 0 ≤ p) (z : ℝ) :
    -(p * log p) + p*z ≤ exp z - p := by
  rcases hp.eq_or_lt with he|he
  · rw [←he]; simpa using (exp_pos z).le
  have ht := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < exp z / p by positivity)) hp
  rw [log_div (exp_pos _).ne' he.ne',log_exp,mul_sub p (exp z / p),mul_div_cancel₀ _ he.ne'] at ht
  linarith

namespace StationaryLaw
variable (P : StationaryLaw T)

def pointH (x : X) := ∑ i, -(P.q i x * log (P.q i x))

omit [CompactSpace X] [BorelSpace X] in
theorem pointH_int : Integrable P.pointH P.ν := by
  refine integrable_finsetSum _ fun i _ => (integrable_const 1).mono' ?_ (Eventually.of_forall ?_)
  · have h := (P.measurable i).mul (P.measurable i).log
    exact h.neg.aestronglyMeasurable
  intro x
  have hh := negMulLog_nonneg (P.nonneg i x) (P.q_le i x)
  rw [negMulLog_def] at hh
  simp only [neg_mul] at hh
  have h := var_log_test (P.nonneg i x) 0
  rw [exp_zero] at h
  simp only [Real.norm_eq_abs,abs_of_nonneg hh]
  linarith [P.nonneg i x]

theorem gibbs {ε : ℝ} (a : EdgePotential X) (ha : ∀ x, ∑ i, exp (a i x) ≤ 1 + ε) :
    P.entropy + P.expected a ≤ ε := by
  change (∫ x, P.pointH x ∂P.ν) + (∫ x, P.mix a x ∂P.ν) ≤ _
  rw [←integral_add P.pointH_int (P.mix_int a)]
  have he : (∫ _ : X, ε ∂P.ν) = ε := by simp
  refine le_trans (integral_mono (P.pointH_int.add (P.mix_int a)) (integrable_const ε) ?_) he.le
  intro x
  simp only [pointH,mix,←sum_add_distrib]
  have h := sum_le_sum (s:=univ) fun i _ => var_log_test (P.nonneg i x) (a i x)
  rw [sum_sub_distrib,P.total] at h
  linarith [ha x]

theorem entropy_le (hr : ∀ i x, 0 < r i x) (h : spectralTest T r d) :
    P.entropy ≤ d * P.cost r := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨f,hf,hf'⟩ := h.2 ε hε
  let u : C(X,ℝ) := ⟨fun x => log (f x), f.continuous.log fun x => (hf x).ne'⟩
  let a : EdgePotential X := (0 : EdgePotential X) - (varWeight hr d + varDrift T u)
  have ha (x : X) : ∑ i, exp (a i x) ≤ 1 + ε := by
    refine le_trans (le_of_eq ?_) ((div_le_iff₀ (hf x)).mpr (hf' x))
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    have hi : a i x = log (r i x) * (-d) + log (f (T i x)) - log (f x) := by
      change 0 - (d * log (r i x) + (log (f x) - log (f (T i x)))) = _
      ring
    rw [hi,rpow_def_of_pos (hr i x),exp_sub,exp_add,exp_log (hf x),exp_log (hf (T i x))]
  have he := P.gibbs a ha
  have hz : P.expected 0 = 0 := by simp [expected,mix]
  rw [show a = 0 - (varWeight hr d + varDrift T u) from rfl,
    expected_sub,expected_add,expected_drift,expected_weight,hz] at he
  linarith

theorem ratio_le (hr : ∀ i x, 5/2 ≤ r i x) (h : spectralTest T r d) : P.ratio r ≤ d :=
  (div_le_iff₀ (P.cost_pos hr)).mpr (P.entropy_le (fun i x => by linarith [hr i x]) h)

end StationaryLaw

end
end Rigidity
