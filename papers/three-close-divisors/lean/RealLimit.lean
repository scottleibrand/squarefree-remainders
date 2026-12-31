import RealSaving

namespace TripleCount.Endpoint
open Real Filter TripleBend
open scoped Topology
noncomputable section

/-- Cost left after removing the exponential and Airy factors, measured
in units of log log log x. -/
def measuredPower (v A x : ℝ) :=
  (log x - log (count A x) - leadingCost v * time x -
    airyCost v * AiryODE.root3 (time x)) / log (time x)

lemma nonempty {A x : ℝ} (hx : 1 ≤ x) : 0 < count A x := by
  have a : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have b : 1 ∈ exceptions A ⌊x⌋₊ := by
    rw [mem]
    refine ⟨⟨by decide,a⟩,?_⟩
    intro i j k hi hj hk u w
    have h := Nat.eq_one_of_dvd_one hi
    have g := Nat.eq_one_of_dvd_one hj
    omega
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,b⟩)

theorem oneSided {v A ε : ℝ} (h : RootRate v) (ha : 1 < A) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, polynomial v - ε ≤ measuredPower v A x := by
  filter_upwards [realUpper h ha he, valueEq v ε, eventually_ge_atTop (1:ℝ),
    logsTop.eventually (eventually_gt_atTop 0)] with x b e p t
  rw [e,←log_le_iff_le_exp (nonempty p)] at b
  rw [measuredPower,le_div_iff₀ t]
  unfold target fee at b
  linarith only [b]

theorem exactPower {v A : ℝ} (h : RootRate v) (ha : 1 < A)
    (lo : Lower (price (leadingCost v) (airyCost v) (polynomial v)) L) :
    Tendsto (measuredPower v A) atTop (𝓝 (polynomial v)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [realBand h lo ha (half_pos he),valueEq v (-(ε/2)),
    oneSided h ha (half_pos he),eventually_ge_atTop (1:ℝ),
    logsTop.eventually (eventually_gt_atTop 0)] with x b e u p t
  have l := b.1
  rw [e,←le_log_iff_exp_le (nonempty p)] at l
  have k : measuredPower v A x ≤ polynomial v + ε/2 := by
    rw [measuredPower,div_le_iff₀ t]
    unfold target fee at l
    linarith only [l]
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [k,u,he]

end
end TripleCount.Endpoint
#print axioms TripleCount.Endpoint.oneSided
#print axioms TripleCount.Endpoint.exactPower
