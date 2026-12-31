import TripleRelease
import TripleDigits
import RealJoint

namespace TripleCount
open Real Filter
open scoped Topology

/-- The three coefficients in the exceptional-set estimate. -/
theorem decimalIntervals :
    (1135132382713655 / 10^18 < leadingCost root ∧ leadingCost root < 1135132382713656 / 10^18) ∧
    (76002110736457206 / 10^18 < airyCost root ∧ airyCost root < 76002110736457207 / 10^18) ∧
    (795248646187809233 / 10^18 < polynomial root ∧ polynomial root < 795248646187809234 / 10^18) :=
  AiryODE.Arc.three_digits rootSpec.pos rootSpec.range.2.le rootSpec.eq

theorem uniformBand {a b ε : ℝ} (ha : 1 < a) (hab : a ≤ b) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ A ∈ Set.Icc a b,
      let F := x / (log x)^(leadingCost root) *
        exp (-airyCost root * (log (log x))^((1:ℝ)/3))
      F / (log (log x))^(polynomial root + ε) ≤ (strict A ⌊x⌋₊).card ∧
      (strict A ⌊x⌋₊).card ≤ Endpoint.count A x ∧
      Endpoint.count A x ≤ F / (log (log x))^(polynomial root - ε) := by
  filter_upwards [Endpoint.uniform ha (show a ≤ b+1 by linarith) he] with x h
  intro A hA
  have w := h (A+1) ⟨by linarith [hA.1],by linarith [hA.2]⟩
  have j := h A ⟨hA.1,by linarith [hA.2]⟩
  have m := bracket A ⌊x⌋₊
  dsimp only
  rw [←sub_neg_eq_add]
  exact ⟨w.1.trans (Nat.cast_le.mpr (Finset.card_le_card m.1)),
    Nat.cast_le.mpr (Finset.card_le_card m.2), j.2⟩

end TripleCount
#print axioms TripleCount.threeDivisorLaw
#print axioms TripleCount.uniformBand
#print axioms TripleCount.Endpoint.expansion
#print axioms TripleCount.decimalIntervals
#print axioms TripleCount.measuredLimit
#print axioms TripleCount.beyondPowers
