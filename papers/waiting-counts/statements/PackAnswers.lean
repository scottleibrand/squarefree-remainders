import PackApply
import DefectGlobal
import RepairCriterion

namespace Pack
open Finset Real Filter NumberField IsDedekindDomain MvPolynomial
open scoped Classical Topology
noncomputable section
variable {k n m d p : ℕ} {s : ℚ} {S : Finset ℕ}

open Defect
open ShiftGap ExceptionQuestion
open PairBound PairBound.Law PairBound.Law.Far PairBound.Law.Runs

/-- All number-theoretic input for the count comparison comes from Theorem B. -/
theorem rem_of_sharp (thm : Source.SharpHigherAbc) : RemInput :=
  fun B {_} dp => budget (from_sharp thm) B dp

theorem cap_of_sharp (thm : Source.SharpHigherAbc) : SquareCap :=
  (rem_of_sharp thm).cap

theorem roots (thm : Source.SharpHigherAbc) (δ : ℝ) (dp : 0 < δ) :
    ∃ D : ℕ, ∀ (n : ℕ) (T : Finset ℕ), Odd n →
      (∀ e ∈ T, 2^e < n ∧ ∃ u : ℕ, u^2 ∣ n-2^e ∧ (n:ℝ)^δ ≤ u) → T.card ≤ D :=
  cap_of_sharp thm dp

theorem half_of_sharp (thm : Source.SharpHigherAbc) (pos : 0 < Envelope.θ) :
    atMost E (1/2) :=
  Defect.half (cap_of_sharp thm) pos

theorem bands_of_sharp (thm : Source.SharpHigherAbc) {η : ℝ}
    (ep : 0 < η) (eu : η ≤ 1/2) : ∀ᶠ X : ℝ in atTop, Repair.Good X η :=
  Repair.bands (cap_of_sharp thm) ep eu

theorem criterion_of_sharp (thm : Source.SharpHigherAbc) {β : ℝ} (h : 1/2 < β) :
    globalCount Far.failure β ↔ Price.decay (1-β) :=
  Repair.criterion (cap_of_sharp thm) h

#print axioms roots
#print axioms half_of_sharp
#print axioms bands_of_sharp
#print axioms criterion_of_sharp
end
end Pack
