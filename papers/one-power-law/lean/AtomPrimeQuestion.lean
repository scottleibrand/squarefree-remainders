import AtomAllQuestion

/-! Pointwise absence of concentration away from zero. We do not
assume convergence of a distribution to define what this means. -/

namespace LocalLaw
open Filter
open scoped Topology

def noPositiveClaim : Prop :=
  (∀ z : ℝ, 0 < z → ¬ mass z) ∧ Tendsto allRate atTop (𝓝 0) ∧
    Tendsto allProduct atTop (𝓝 0) ∧ ¬ Summable weight

end LocalLaw
