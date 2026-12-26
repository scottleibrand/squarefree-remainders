import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-! The sole analytic input here is a two-pole additive sum over
a prime field with both coefficients nonzero. -/
namespace PairLocal
open Finset
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ψ : AddChar (ZMod p) ℂ} {t c d : ZMod p}

def phase (ψ : AddChar (ZMod p) ℂ) (c b : ZMod p) :=
  ∑ v ∈ univ.erase (0 : ZMod p), ψ (c*v + b*(v⁻¹)^2)

def weil : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], 2 < p →
    ∀ ψ : AddChar (ZMod p) ℂ, ψ.IsPrimitive →
    ∀ c b : ZMod p, c ≠ 0 → b ≠ 0 → ‖phase ψ c b‖ ≤ 3*Real.sqrt p

def aux (ψ : AddChar (ZMod p) ℂ) (t c d : ZMod p) :=
  ∑ v, ∑ j, (↑(quadraticChar (ZMod p) (j*v^2 + t)) : ℂ) * ψ (c*v + d*j)

def unitSum (ψ : AddChar (ZMod p) ℂ) (t c d : ZMod p) :=
  ∑ v, ∑ j, if v ≠ 0 ∧ j*v^2+t = 0 then ψ (c*v + d*j) else 0

def auxBound : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], 2 < p →
    ∀ ψ : AddChar (ZMod p) ℂ, ψ.IsPrimitive →
    ∀ t c d : ZMod p, t ≠ 0 → ‖aux ψ t c d‖ ≤ 3*(p : ℝ)

def unitBound : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], 2 < p →
    ∀ ψ : AddChar (ZMod p) ℂ, ψ.IsPrimitive →
    ∀ t c d : ZMod p, t ≠ 0 → (c ≠ 0 ∨ d ≠ 0) →
      ‖unitSum ψ t c d‖ ≤ 3*Real.sqrt p

end
end PairLocal
