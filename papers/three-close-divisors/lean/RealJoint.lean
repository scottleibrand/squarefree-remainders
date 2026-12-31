import RealLimit
import TripleJoint
namespace TripleCount.Endpoint
open Real Filter TripleBend
open scoped Topology
noncomputable section

/-- The constants in the two independently assembled bounds coincide,
including the analytic definition of the Airy zero. -/
theorem limit {A : ℝ} (ha : 1 < A) :
    Tendsto (measuredPower root A) atTop (𝓝 (polynomial root)) :=
  exactPower rootSpec ha (geometricLower rootSpec.range rootSpec.eq)

theorem expansion {A : ℝ} (ha : 1 < A) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ x : ℝ in atTop,
      count A x = x / (log x)^(leadingCost root) *
        exp (-airyCost root * (log (log x))^((1:ℝ)/3)) /
        (log (log x))^(polynomial root + e x) := by
  let p := polynomial root
  refine ⟨fun x => measuredPower root A x - p,?_,?_⟩
  · simpa [p] using (limit ha).sub_const p
  filter_upwards [eventually_gt_atTop (1:ℝ),timeTop.eventually (eventually_gt_atTop 0),
    logsTop.eventually (eventually_gt_atTop 0)] with x g b u
  have h := zero_lt_one.trans g
  have t := log_pos g
  have z := nonempty (A:=A) g.le
  change _ = x / (log x)^(leadingCost root) *
    exp (-airyCost root * time x^((1:ℝ)/3)) / (time x)^(p+(measuredPower root A x-p))
  rw [show p+(measuredPower root A x-p) = measuredPower root A x by ring, rpow_def_of_pos t,rpow_def_of_pos b (measuredPower root A x)]
  conv_rhs => lhs;lhs;lhs;rw [←exp_log h]
  rw [←exp_sub,←exp_add,←exp_sub,measuredPower,mul_div_cancel₀ _ (ne_of_gt u)]
  conv_lhs => rw [←exp_log z]
  congr 1
  norm_num [AiryODE.root3,time]
  ring

lemma fewer {a b : ℝ} (l : a ≤ b) (x : ℝ) : count b x ≤ count a x := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n h
  rw [mem] at h ⊢
  exact ⟨h.1, fun i j k hi hj hk u w =>
    (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg i)).trans (h.2 i j k hi hj hk u w)⟩

/-- Uniform in A on each fixed closed interval [a,b] inside (1,∞).
The upper and lower cutoff choices are independent of the interior A. -/
theorem uniform {a b ε : ℝ} (ha : 1 < a) (hab : a ≤ b) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ A ∈ Set.Icc a b,
      value root (-ε) x ≤ count A x ∧ count A x ≤ value root ε x := by
  have lo := geometricLower rootSpec.range rootSpec.eq
  filter_upwards [realBand rootSpec lo (ha.trans_le hab) he,realUpper rootSpec ha he]
    with x l u
  exact fun _ k => ⟨l.1.trans (fewer k.2 x),(fewer k.1 x).trans u⟩

end
end TripleCount.Endpoint
#print axioms TripleCount.Endpoint.limit
#print axioms TripleCount.Endpoint.expansion
#print axioms TripleCount.Endpoint.uniform
