import Rigidity.SpectralSpace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The variational principle of memory-pressure.tex on arbitrary compact
metric state spaces. The test for criticality comes from SpectralSpace. -/
namespace Rigidity
open MeasureTheory Finset Real Filter
open scoped CompactlySupported Topology ENNReal Classical
noncomputable section
variable {X : Type} [MetricSpace X] [CompactSpace X]
  {T : Bool → C(X,X)} {r : Bool → C(X,ℝ)} {d : ℝ}
variable [MeasurableSpace X] [BorelSpace X]


structure StationaryLaw (T : Bool → C(X,X)) where
  ν : Measure X
  prob : IsProbabilityMeasure ν
  q : Bool → X → ℝ
  measurable : ∀ i, Measurable (q i)
  nonneg : ∀ i x, 0 ≤ q i x
  total : ∀ x, ∑ i, q i x = 1
  balance : ν = ∑ i, (ν.withDensity (fun x => ENNReal.ofReal (q i x))).map (T i)

namespace StationaryLaw
attribute [instance] prob

def entropy (P : StationaryLaw T) :=
  ∫ x, ∑ i, -(P.q i x * log (P.q i x)) ∂P.ν

def cost (P : StationaryLaw T) (r : Bool → C(X,ℝ)) :=
  ∫ x, ∑ i, P.q i x * log (r i x) ∂P.ν

def ratio (P : StationaryLaw T) (r : Bool → C(X,ℝ)) := P.entropy / P.cost r

end StationaryLaw

def stationaryMaximum (T : Bool → C(X,X)) (r : Bool → C(X,ℝ)) (d : ℝ) :=
  IsGreatest (Set.range fun P : StationaryLaw T => P.ratio r) d

end
end Rigidity
