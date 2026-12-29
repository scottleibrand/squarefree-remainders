import Rigidity.PressPolicy
import Rigidity.ConvTransport

/-! Comparison of two events in one history. A transport need only
reflect the finer partitions on its source event. Its cost is at most
a factor two when some bonus for a fully constant column can be lost. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

def atomTransport (k : ℕ) : Prop :=
  ∀ {L : SplitRows k} {n : ℕ} {p : Prices k} {C : PressCuts p} {U : SplitSet k}
    {q : BitColumn k → ℝ} {t : ℝ},
    (∀ i, 0 < p i) → pressFloor p U t → q ∈ splitLaws L n →
    (∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t q) →
    ∀ v ∈ U, ∀ (F : BitColumn k → BitColumn k) (A B : BitColumn k → Prop) (loss : Prop),
    (∀ x, A x → liftBits x ∈ rowSpace L n → liftBits (F x) ∈ rowSpace L n) →
    (∀ x, A x → pressLetters L U (pressBlack k) x → loss) →
    (∀ x, A x → ∀ j ∈ U, C.order v < C.order j → splitLetter L j (F x) = splitLetter L j x) →
    (∀ u, C.order u ≤ C.order v → ∀ x, A x → ∀ y,
      pressLetters L (C.mask u ∩ U) (F x) y → B y) →
    (∀ u, C.order u ≤ C.order v → ∀ x, A x → ∀ y, A y →
      pressLetters L (C.mask u ∩ U) (F x) (F y) → pressLetters L (C.mask u ∩ U) x y) →
    eventMass q A ≤ (if loss then 2 else 1) * eventMass q B

end
end Rigidity
