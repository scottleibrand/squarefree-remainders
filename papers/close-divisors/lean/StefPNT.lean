import StefEndpoints
import StefDiscrete
import PrimeNumberTheoremAnd.StrongPNT

namespace StefPrime
open StefCount Compare Real

theorem psiEstimate : PsiEstimate := fromPNT StrongPNT

theorem arithmetic {A : ℝ} (ha : 1 < A) (walk : Ballot) (boxes : BoxBound) :
    Matching A := fromBoxes ha walk psiEstimate boxes

/-- Only the two walk inputs remain. No matching-order claim is made
without them. The lower and upper hypotheses are independent. -/
theorem closeDivisors (walk : Ballot) {F : Test} (soft : Soft F) :
    (∀ A : ℝ, 1 < A → OrderReal (exceptions A) ∧ OrderReal (separated A)) ∧
    (∀ d : ℝ, 0 < d → OrderReal (quiet d)) :=
  allEndpoints fun _ ha => arithmetic ha walk (fromSoft soft)

/-- The final formulation needs only estimates for integer-time walks. -/
theorem discrete (walk : Ballot) (upper : StefGrid.Decay) :
    (∀ A : ℝ, 1 < A → OrderReal (exceptions A) ∧ OrderReal (separated A)) ∧
    (∀ d : ℝ, 0 < d → OrderReal (quiet d)) :=
  closeDivisors walk (StefGrid.bridge upper)

#print axioms discrete
#print axioms StrongPNT
#print axioms psiEstimate
#print axioms arithmetic
#print axioms closeDivisors
end StefPrime
