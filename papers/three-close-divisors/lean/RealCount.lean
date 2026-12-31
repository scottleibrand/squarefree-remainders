import RealPrice
namespace TripleCount.Endpoint
open TripleBend Real Filter
open scoped Topology
noncomputable section

def count (A x : ℝ) := ((exceptions A ⌊x⌋₊).card:ℝ)

def value (v ε x : ℝ) :=
    x / (log x)^(leadingCost v) * exp (-airyCost v * time x^((1:ℝ)/3)) /
    (time x)^(polynomial v - ε)

lemma timeTop : Tendsto time atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop
lemma logsTop : Tendsto (fun x => log (time x)) atTop atTop := tendsto_log_atTop.comp timeTop

lemma valueEq (v ε : ℝ) :
    ∀ᶠ x : ℝ in atTop, value v ε x = exp (target v x + ε * log (time x)) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    timeTop.eventually (eventually_gt_atTop 0)] with x p q u
  rw [value,rpow_def_of_pos q,rpow_def_of_pos u (polynomial v - ε)]
  conv_lhs => lhs;lhs;lhs;rw [←exp_log p]
  rw [←exp_sub,←exp_add,←exp_sub]
  unfold target fee time AiryODE.root3
  norm_num
  ring_nf

lemma absorb {v ε : ℝ} (h : RootRate v) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      target v ⌊x⌋₊ + ε/2 * L ⌊x⌋₊ ≤ target v x + ε * log (time x) ∧
      target v x - ε * log (time x) ≤ target v ⌊x⌋₊ - ε/2 * L ⌊x⌋₊ := by
  filter_upwards [floorCost h,logsTop.eventually (eventually_ge_atTop (loss v / (ε/2)))]
    with x b t
  have k := (div_le_iff₀ (half_pos he)).mp t
  have z := mul_le_mul_of_nonneg_left b.1 he.le
  obtain ⟨l,r⟩ := abs_le.mp b.2
  unfold L
  constructor <;> linarith only [k,z,l,r]

theorem realUpper {v A ε : ℝ} (h : RootRate v) (ha : 1 < A) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, count A x ≤ value v ε x := by
  filter_upwards [tendsto_nat_floor_atTop.eventually (tripleUpper h ha (half_pos he)),
    valueEq v ε,absorb h he] with x u e k
  rw [e]
  apply u.trans
  rw [exp_le_exp]
  exact (targetNat v ⌊x⌋₊ ▸ k.1)

theorem realBand {v A ε : ℝ} (h : RootRate v)
    (lo : Lower (price (leadingCost v) (airyCost v) (polynomial v)) L)
    (ha : 1 < A) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, value v (-ε) x ≤ count A x ∧ count A x ≤ value v ε x := by
  have band := power lo (upperGeometry h)
  filter_upwards [tendsto_nat_floor_atTop.eventually (band _ ha _ (half_pos he)),
    realUpper h ha he,valueEq v (-ε),absorb h he] with x b u e k
  refine ⟨?_,u⟩
  rw [e,neg_mul,←sub_eq_add_neg]
  refine le_trans (exp_le_exp.mpr k.2) ?_
  rw [targetNat]
  exact b.1

end
end TripleCount.Endpoint
#print axioms TripleCount.Endpoint.realUpper
#print axioms TripleCount.Endpoint.realBand
