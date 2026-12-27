import NearWindow
import SplitLog

namespace ShiftGap.Price.Shortlist
open Finset Real Filter Envelope Protected.Moment PairBound Law.Far
open scoped Classical
noncomputable section

theorem low_cost_tail (ctrl : TailControl copiesAt) : LowCost := by
  intro zero ε ep
  apply sublinear_of_discount _ ep
  intro δ dp
  obtain ⟨K,kp,h⟩ := rapid_patterns ctrl
  filter_upwards [h,extra_log kp dp] with z q cheap
  obtain ⟨η,pos,cost⟩ := q
  obtain ⟨s,n,hs,b,u⟩ := priced_pattern zero pos cost
  exact ⟨s,n,hs,b,(mul_le_mul_of_nonneg_right u
    (mul_nonneg (by norm_num) (log_natCast_nonneg z))).trans cheap⟩

theorem gap_tail (ctrl : TailControl copiesAt) :
    (0 < θ ∧ ∀ β : ℝ, 28/43 < β → globalCount failure β) ∨
    (θ = 0 ∧ ∀ δ ε : ℝ, 0 < δ → 0 < ε → ε < 1 → ∀ᶠ X : ℕ in atTop,
      ∀ b r : ℕ, b+r ≤ X → (X:ℝ)^δ ≤ r →
       (r:ℝ)^(1-ε) ≤ (((Ioc b (b+r)).filter failure).card:ℝ)) :=
  count_gap_of_cost (low_cost_tail ctrl)

theorem iff_tail (ctrl : TailControl copiesAt) : saving ↔ 0 < θ :=
  saving_iff_of_cost (low_cost_tail ctrl)

theorem required_tail (ctrl : TailControl copiesAt) (truth : eventually_representable) :
    0 < θ := required_of_cost (low_cost_tail ctrl) truth

theorem iff_log (u : LogBudget copiesAt) : saving ↔ 0 < θ :=
  iff_tail u.control

theorem required_log (u : LogBudget copiesAt) (truth : eventually_representable) :
    0 < θ := required_tail u.control truth

#print axioms iff_log
#print axioms required_log
#print axioms low_cost_tail
#print axioms gap_tail
#print axioms iff_tail
#print axioms required_tail
end
end ShiftGap.Price.Shortlist
