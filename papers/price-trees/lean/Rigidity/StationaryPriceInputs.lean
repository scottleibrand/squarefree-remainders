import Rigidity.PriceSpace
import Rigidity.StationaryInputs
import Rigidity.SpectralEstimates
import Rigidity.RateInputs
import Mathlib.Topology.Metrizable.Uniformity

/-! The objective and state space from memory-pressure, Theorem 1.
The metric is compatible with the topology of convergence on finite sets
of edges. Only the induced Borel structure enters the laws. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {k m n : ℕ} {L : SplitRows k} {p q : Prices k} {W : Slot k → List Bool}
  {z d R : ℝ}

instance price_metrizable : TopologicalSpace.MetrizableSpace PriceSpace :=
  TopologicalSpace.MetrizableSpace.subtype {x : PriceBox | priceAdmissible x}

def priceStationaryMaximum (d : ℝ) : Prop :=
  letI : MetricSpace PriceSpace := TopologicalSpace.metrizableSpaceMetric PriceSpace
  letI : MeasurableSpace PriceSpace := borel PriceSpace
  letI : BorelSpace PriceSpace := ⟨rfl⟩
  stationaryMaximum (X:=PriceSpace) priceChild priceRatio d

def priceCollatz (s : ℝ) := sInf {b : ℝ | ∃ f : C(PriceSpace,ℝ),
    (∀ x, 0 < f x) ∧ b = spectralEnvelope priceChild priceRatio s f}

def priceCritical (d : ℝ) : Prop :=
  ∀ s : ℝ, Tendsto (fun n : ℕ => (spectralMax priceChild priceRatio s n)^((n:ℝ)⁻¹))
    atTop (𝓝 (priceCollatz s)) ∧ (priceCollatz s = 1 ↔ s = d)

def stationaryVariational : Prop :=
  ∃ z d : ℝ, limitingExponent z ∧ 0 < d ∧ z = d/(1+d) ∧
    priceStationaryMaximum d ∧ priceCritical d


end
end Rigidity
