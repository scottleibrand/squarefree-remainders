import Finite
import FundedDecay

/-! Passing from the variational test to rare ties requires only the
chain-price bound already used to rule out all finite alphabets. -/
namespace Ties
open Filter Finset Real
open scoped Topology
noncomputable section
variable {p μ : Word → ℝ} {d lo hi K : ℝ}

theorem ties_thin (H : Growth p) (X : LocalTests p)
    (G : Current p μ d lo hi) (pos : 0 < K) (C : ChainPrices d K) (D) :
    Tendsto (share μ (Tied p D)) atTop (𝓝 0) :=
  G.decay H (X.pass H) (verified_slopes H X) pos (C.comparisons H (supports H)) D

#print axioms ties_thin
end
end Ties
