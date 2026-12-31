import BendConclusion
import JointUpper

/- End-to-end upper theorem. No stochastic, asymptotic, or numerical
inputs are parameters. The lower estimate is a separate statement. -/
namespace TripleCount
open TripleBend Real Filter Finset
open scoped Classical
noncomputable section

def root := Classical.choose rootExists.exists

theorem rootSpec : RootRate root := Classical.choose_spec rootExists.exists

theorem rootUnique {v : ℝ} (h : RootRate v) : v = root := rootExists.unique h rootSpec

theorem upperGeometry {v : ℝ} (h : RootRate v) :
    Upper (price (leadingCost v) (airyCost v) (powerTerm v)) L :=
  timeUpper (leadingPositive h).le (leadingSmall h.pos h.eq) (airyNonneg h)
    (powerPos h).le (TripleBend.fullTime h)

theorem tripleUpper {v : ℝ} (h : RootRate v) {A ε : ℝ} (ha : 1 < A) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((exceptions A N).card:ℝ) ≤
      exp (log N - price (leadingCost v) (airyCost v) (powerTerm v) N + ε * L N) :=
  countUpper (leadingPositive h).le (leadingSmall h.pos h.eq) (airyNonneg h)
    (powerPos h).le (TripleBend.fullTime h) ha he

theorem threeDivisors (A ε : ℝ) (ha : 1 < A) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (((Ioc 0 N).filter fun n => ∀ d e f : ℕ, d ∣ n → e ∣ n → f ∣ n →
        d < e → e < f → A * d ≤ f).card:ℝ) ≤
      exp (log N - (leadingCost root * log (log N)
        + airyCost root * (log (log N))^((1:ℝ)/3)
        + powerTerm root * log (log (log N))) + ε * log (log (log N))) :=
  tripleUpper rootSpec ha he

theorem deltaUpper {w ε : ℝ} (hw : 0 < w) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (((Ioc 0 N).filter fun n => StefPrime.delta w n ≤ 2).card:ℝ) ≤
      exp (log N - price (leadingCost root) (airyCost root) (powerTerm root) N + ε * L N) := by
  filter_upwards [tripleUpper rootSpec (one_lt_exp_iff.mpr hw) he] with N h
  have e : ((Ioc 0 N).filter fun n => StefPrime.delta w n ≤ 2) = exceptions (exp w) N := by
    ext n; rw [mem_filter,mem_Ioc,mem]
    exact and_congr_right fun k => hooley k.1 w
  rwa [e]

end
end TripleCount
#print axioms TripleCount.rootSpec
#print axioms TripleCount.upperGeometry
#print axioms TripleCount.threeDivisors
#print axioms TripleCount.deltaUpper
