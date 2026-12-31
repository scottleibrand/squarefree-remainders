import TripleJoint
import RealLimit
import TripleSize

/- Arithmetic statement at real cutoffs. All probabilistic, spectral,
   discretization and prime-transfer estimates are discharged. -/
namespace TripleCount
open Real Filter Finset Endpoint
open scoped Classical Topology
noncomputable section

theorem countBand {A ε : ℝ} (ha : 1 < A) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, value root (-ε) x ≤ count A x ∧ count A x ≤ value root ε x :=
  realBand rootSpec (geometricLower rootSpec.range rootSpec.eq) ha he

theorem threeDivisorLaw (A ε : ℝ) (ha : 1 < A) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      let n := ⌊x⌋₊
      let R := (((Ioc 0 n).filter fun m => ∀ d e f : ℕ, d ∣ m → e ∣ m → f ∣ m →
        d < e → e < f → A * d ≤ f).card : ℝ)
      let S := ((strict A n).card : ℝ)
      let D := (((Ioc 0 n).filter fun m => StefPrime.delta (log A) m ≤ 2).card : ℝ)
      let t := log (log x)
      let F := x / (log x)^(leadingCost root) * exp (-airyCost root * t^((1:ℝ)/3))
      D = R ∧ F / t^(polynomial root - (-ε)) ≤ S ∧ S ≤ R ∧ R ≤ F / t^(polynomial root - ε) := by
  filter_upwards [countBand ha he, countBand (show 1 < A+1 by linarith) he] with x b c
  have eq : ((Ioc 0 ⌊x⌋₊).filter fun m => StefPrime.delta (log A) m ≤ 2) = exceptions A ⌊x⌋₊ := by
    ext m
    rw [mem_filter,mem_Ioc,mem]
    apply and_congr_right
    intro j
    rw [hooley j.1,exp_log (by linarith : 0 < A)]
  have h := bracket A ⌊x⌋₊
  exact ⟨congrArg (fun s : Finset ℕ => (s.card : ℝ)) eq,
    c.1.trans (Nat.cast_le.mpr (card_le_card h.1)),
    Nat.cast_le.mpr (card_le_card h.2), b.2⟩

theorem measuredLimit {A : ℝ} (ha : 1 < A) :
    Tendsto (measuredPower root A) atTop (𝓝 (polynomial root)) :=
  exactPower rootSpec ha (geometricLower rootSpec.range rootSpec.eq)

theorem positiveTerms :
    0 < leadingCost root ∧ leadingCost root < 1/400 ∧ 0 < airyCost root ∧
      0 < polynomial root ∧ polynomial root < 5/6 := coefficients rootSpec

theorem coefficientRanges :
    (7/10000 < leadingCost root ∧ leadingCost root < 18/10000) ∧
    (79/100 < polynomial root ∧ polynomial root < 80/100) :=
  TripleEntropy.costRanges rootSpec.pos rootSpec.eq

theorem beyondPowers {A : ℝ} (ha : 1 < A) (r : ℝ) :
    Tendsto (fun x => count A x / (x/(log x)^(leadingCost root) / (log (log x))^r))
      atTop (𝓝 0) := everyPower rootSpec ha r

end
end TripleCount
#print axioms TripleCount.threeDivisorLaw
#print axioms TripleCount.measuredLimit
#print axioms TripleCount.positiveTerms
#print axioms TripleCount.beyondPowers
#print axioms TripleCount.rootUnique
#print axioms TripleCount.coefficientRanges
