import PairLocalStatement
import Mathlib.FieldTheory.Finite.Trace

/-! The point-count side only needs a bound with p-dependent
constant, on sufficiently large even-degree extensions. -/
namespace PairLfun
open Finset Filter
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ψ : AddChar (ZMod p) ℂ} {c b : ZMod p}

def sumOver (K : Type*) [Field K] [Fintype K] [Algebra (ZMod p) K]
    (ψ : AddChar (ZMod p) ℂ) (c b : ZMod p) : ℂ :=
  ∑ x ∈ univ.erase (0 : K), ψ (Algebra.trace (ZMod p) K
    (algebraMap (ZMod p) K c * x + algebraMap (ZMod p) K b * (x⁻¹)^2))

def traceSum (ψ : AddChar (ZMod p) ℂ) (c b : ZMod p) (r : ℕ) : ℂ :=
  letI : Fintype (GaloisField p r) := Fintype.ofFinite _
  sumOver (GaloisField p r) ψ c b

def eventual : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], 2 < p →
    ∀ ψ : AddChar (ZMod p) ℂ, ψ.IsPrimitive →
    ∀ c b : ZMod p, c ≠ 0 → b ≠ 0 →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ‖traceSum ψ c b (2*r)‖ ≤ C*(p : ℝ)^r

end
end PairLfun
