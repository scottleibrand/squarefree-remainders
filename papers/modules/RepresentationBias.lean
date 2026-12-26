import RepresentationClass

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

theorem three_ratio (kp : 0 < k) (a : ℕ) :
    model 3 6 k a / expected 3 = relative k a := by
  rw [three kp,mul_div_cancel_right₀ _ (expected_pos 3).ne']

theorem bias : biasClaim := by
  obtain ⟨K,pk,high⟩ := high_classes
  constructor
  · intro k kp a odd
    simpa only [mod_nine,three_ratio kp] using low_class period_six kp odd
  refine ⟨K,pk,?_⟩
  intro k big a odd
  simpa only [mod_nine,three_ratio (pk.trans_le big)] using
    high k big 3 6 period_six a odd

end
end Representation
