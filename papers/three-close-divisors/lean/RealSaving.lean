import RealCount
namespace TripleCount.Endpoint
open Real TripleBend Filter
open scoped Topology
noncomputable section

def referenceSize (v r x : ℝ) := x / (log x)^(leadingCost v) / (time x)^r

lemma feeLimit {c : ℝ} (hc : 0 < c) (r : ℝ) :
    Tendsto (fun x => exp (r*log (time x) - c*(time x)^((1:ℝ)/3))) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp timeTop
  have z := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/3)).tendsto_div_nhds_zero
  have p : Tendsto (fun x => r*(log (time x) / (time x)^((1:ℝ)/3))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (z.comp timeTop).const_mul r
  have g := tendsto_exp_neg_atTop_nhds_zero.comp (ht.const_mul_atTop (half_pos hc))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g
  · exact Eventually.of_forall fun x => (exp_pos _).le
  filter_upwards [p.eventually (gt_mem_nhds (half_pos hc)),
    timeTop.eventually (eventually_gt_atTop 0)] with x u f
  have i : r * (log (time x) / time x ^ ((1:ℝ)/3)) < c/2 := u
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at i
  apply exp_le_exp.mpr
  change _ ≤ -(c/2 * time x ^ ((1:ℝ)/3))
  linarith only [i]

lemma ratioExact (v r : ℝ) :
    ∀ᶠ x : ℝ in atTop, 0 < referenceSize v r x ∧
      value v (polynomial v) x / referenceSize v r x =
        exp (r * log (time x) - airyCost v * time x ^ ((1:ℝ)/3)) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    timeTop.eventually (eventually_gt_atTop 0)] with x p q u
  have t : 0 < x/(log x)^(leadingCost v) := by positivity
  refine ⟨by unfold referenceSize; positivity,?_⟩
  rw [value,referenceSize,sub_self,rpow_zero,div_one,
    rpow_def_of_pos u r,div_div_eq_mul_div,mul_assoc,mul_div_cancel_left₀ _ t.ne',
    ← exp_add]
  congr 1;ring

/-- No fixed power of log log x can absorb the Airy saving, even if
one ignores the subsequent power term. -/
theorem everyPower {v A : ℝ} (h : RootRate v) (ha : 1 < A) (r : ℝ) :
    Tendsto (fun x => count A x / (x/(log x)^(leadingCost v) / (log (log x))^r))
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (feeLimit (airyPositive h) r)
  · filter_upwards [ratioExact v r] with x e
    exact div_nonneg (Nat.cast_nonneg _) e.1.le
  filter_upwards [ratioExact v r,realUpper h ha (show 0 < polynomial v from powerPos h)]
    with x e k
  exact (div_le_div_of_nonneg_right k e.1.le).trans_eq e.2

end
end TripleCount.Endpoint
#print axioms TripleCount.Endpoint.everyPower
