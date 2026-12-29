import BandMoments

/-! The iterated approximation forces convergence of both the band constants
and the original statistic, without interchanging two unrestricted limits. -/
open Filter Topology DeltaOrder
noncomputable section
namespace DeltaLimit.Width

lemma limiting_bands {p : ℕ → ℝ} {b : ℝ → ℝ}
    (ha : Tendsto (fun q => p q.2 - b q.1) bands (𝓝 0)) :
    ∃ c, Tendsto b atTop (𝓝 c) := by
  apply CompleteSpace.complete
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  let t := {z : ℝ | ∀ᶠ x in atTop, dist (p x) z < ε/2}
  refine ⟨t, ?_, ?_⟩
  · have h := eventually_curry_iff.mp (Metric.tendsto_nhds.mp ha (ε/2) (half_pos hε))
    rw [mem_map]
    change ∀ᶠ r : ℝ in atTop, ∀ᶠ x in atTop, dist (p x) (b r) < ε/2
    simpa only [Real.dist_eq, sub_zero] using h
  · intro y hy z hz
    obtain ⟨x,hx,hx'⟩ := (Eventually.and hy hz).exists
    refine (dist_triangle_left _ _ (p x)).trans_lt ?_
    linarith

lemma inner {p : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun q => p q.2) bands (𝓝 c)) : Tendsto p atTop (𝓝 c) := by
  apply tendsto_iff_forall_eventually_mem.mpr
  exact fun s hs => (eventually_curry_iff.mp (h.eventually hs)).exists.choose_spec

theorem complete_bands {b : ℝ → ℝ} (pair : RawEstimate)
    (hb : ∀ R, 0 < R → Tendsto (H R) atTop (𝓝 (b R))) :
    ∃ c : ℝ, Tendsto b atTop (𝓝 c) ∧ ∀ w : ℝ, 0 < w → Tendsto (P w) atTop (𝓝 (w^2*c)) := by
  have he : Tendsto (fun q => H q.1 q.2 - b q.1) bands (𝓝 0) := by
    apply Tendsto.curry (f := fun R x => H R x - b R)
    filter_upwards [eventually_gt_atTop 0] with R hR
    simpa using (hb R hR).sub_const (b R)
  have unit : Tendsto (fun q => P 1 q.2 - b q.1) bands (𝓝 0) := by
    simpa only [one_pow,one_mul,sub_add_sub_cancel,add_zero] using
      (approach pair zero_lt_one).add he
  obtain ⟨c,hc⟩ := limiting_bands unit
  refine ⟨c,hc, fun w hw => ?_⟩
  have hf : Tendsto Prod.fst bands atTop := tendsto_fst.mono_left curry_le_prod
  have hh : Tendsto (fun q => H q.1 q.2) bands (𝓝 c) := by
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using he.add (hc.comp hf)
  apply inner
  have t := (approach pair hw).add (hh.const_mul (w^2))
  rw [zero_add] at t
  exact t.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)

#print axioms complete_bands
end DeltaLimit.Width
