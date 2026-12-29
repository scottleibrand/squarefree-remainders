import Rigidity.StationaryUpper
namespace Rigidity
open MeasureTheory Finset Real Filter
open scoped CompactlySupported Topology ENNReal Classical
noncomputable section
variable {X : Type} [MetricSpace X] [CompactSpace X]
  {T : Bool → C(X,X)} {r : Bool → C(X,ℝ)} {d : ℝ}
variable [MeasurableSpace X] [BorelSpace X]

variable {δ : ℝ}

theorem var_log_gap {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℝ) (hδ : 0 < δ) :
    p * log p - p * log (|t| + δ) ≤ δ⁻¹ * |p-t| := by
  have he : 0 < |t| + δ := by positivity
  rcases hp.eq_or_lt with h|h
  · rw [←h,zero_mul,zero_mul,sub_self]; positivity
  have ht := log_le_sub_one_of_pos (show 0 < p / (|t| + δ) by positivity)
  rw [log_div h.ne' he.ne',show p / (|t| + δ) - 1 = (p - (|t| + δ)) / (|t| + δ) by rw [sub_div,div_self he.ne']] at ht
  rw [←mul_sub,←div_eq_inv_mul]
  refine (mul_le_mul_of_nonneg_left ht hp).trans ?_
  have hf : (p - (|t| + δ)) / (|t| + δ) ≤ |p-t| / δ := by
    refine (div_le_div_of_nonneg_right ?_ he.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hδ (le_add_of_nonneg_left (abs_nonneg _)))
    linarith [le_abs_self t,le_abs_self (p-t)]
  exact (mul_le_mul_of_nonneg_left hf hp).trans (mul_le_of_le_one_left (by positivity) hp')

def varRaw (g : EdgePotential X) (δ : ℝ) (i : Bool) (x : X) := |g i x| + δ

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem varSum_pos (g : EdgePotential X) (hδ : 0 < δ) (x : X) :
    0 < ∑ i, varRaw g δ i x :=
  sum_pos (fun _ _ => add_pos_of_nonneg_of_pos (abs_nonneg _) hδ) univ_nonempty

def varCode (g : EdgePotential X) (hδ : 0 < δ) : EdgePotential X := fun i =>
  ⟨fun x => log (varRaw g δ i x) - log (∑ j, varRaw g δ j x),
    (((g i).continuous.abs.add continuous_const).log fun _ =>
      (add_pos_of_nonneg_of_pos (abs_nonneg _) hδ).ne').sub
      ((continuous_finsetSum univ fun j _ => (g j).continuous.abs.add continuous_const).log
        fun x => (varSum_pos g hδ x).ne')⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem varCode_apply (g : EdgePotential X) (hδ : 0 < δ) (i : Bool) (x : X) :
    varCode g hδ i x = log (varRaw g δ i x) - log (∑ j, varRaw g δ j x) := rfl

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem varCode_mass (g : EdgePotential X) (hδ : 0 < δ) (x : X) :
    ∑ i, exp (varCode g hδ i x) = 1 := by
  have hi (i) : 0 < varRaw g δ i x := add_pos_of_nonneg_of_pos (abs_nonneg _) hδ
  simp only [varCode_apply,exp_sub,exp_log (hi _),exp_log (varSum_pos g hδ x),
    ←sum_div,div_self (varSum_pos g hδ x).ne']

namespace StationaryLaw
variable (P : StationaryLaw T)

def err (g : EdgePotential X) (x : X) := ∑ i, |P.q i x - g i x|

theorem err_int (g : EdgePotential X) : Integrable (P.err g) P.ν :=
  integrable_finsetSum _ fun i _ => ((P.q_int i).sub (var_integrable (g i).continuous)).abs

omit [CompactSpace X] [BorelSpace X] in
theorem code_point (g : EdgePotential X) (hδ : 0 < δ) (x : X) :
    -(P.pointH x) - P.mix (varCode g hδ) x ≤
      2*δ + (1 + δ⁻¹) * P.err g x := by
  have hl := log_le_sub_one_of_pos (varSum_pos g hδ x)
  have hs : (∑ i, varRaw g δ i x) ≤ 1 + P.err g x + 2*δ := by
    have ha (i : Bool) : varRaw g δ i x ≤ P.q i x + |P.q i x - g i x| + δ := by
      unfold varRaw
      have hh := abs_sub_abs_le_abs_sub (g i x) (P.q i x)
      rw [abs_sub_comm (g i x),abs_of_nonneg (P.nonneg i x)] at hh
      linarith
    have hc := sum_le_sum (s:=univ) fun i _ => ha i
    rw [sum_add_distrib,sum_add_distrib,P.total] at hc
    simpa [err] using hc
  have ht := sum_le_sum (s:=univ) fun i _ =>
    var_log_gap (P.nonneg i x) (P.q_le i x) (g i x) hδ
  rw [sum_sub_distrib,←mul_sum] at ht
  simp only [pointH,mix,varCode_apply,sum_neg_distrib,neg_neg,
    mul_sub,sum_sub_distrib,←sum_mul,P.total,one_mul]
  unfold varRaw at *
  unfold err at *
  linarith

end StationaryLaw

end
end Rigidity
