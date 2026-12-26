import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Analysis.Real.Sqrt

/-! For a prime p and a finite extension, the trace of c x + b/x²
has essentially equidistributed fibers. We only need an upper estimate
over even extension degrees. The implied constant may depend on p. -/
namespace PairStep
open Finset Filter
open scoped Classical
noncomputable section

def fiber {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod p) K] (c b : K) (a : ZMod p) : Finset K :=
  (univ.erase (0 : K)).filter fun x => Algebra.trace (ZMod p) K (c*x+b*(x⁻¹)^2) = a

def estimate : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], 2 < p →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      letI : Fintype (GaloisField p (2*r)) := Fintype.ofFinite _
      ∀ c b : GaloisField p (2*r), c ≠ 0 → ∀ a : ZMod p,
        ((fiber c b a).card : ℝ) ≤ (p:ℝ)^(2*r)/p + C*(p:ℝ)^r

def scales : Prop :=
  ∀ {p : ℕ}, 2 < p →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      ∃ S m : ℕ, 0 < S ∧ 0 < m ∧ m ≤ p^(2*r) ∧
        m * (p^(2*r-1)+S+3*m) < p^(2*r)*S ∧
        ∀ N : ℕ, m*N ≤ p^(2*r)*S+2*p^(2*r) →
          (N:ℝ) ≤ (p:ℝ)^(2*r)/p + C*(p:ℝ)^r

def trace_formula : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (r : ℕ), 0 < r →
    ∀ x : GaloisField p (2*r), algebraMap (ZMod p) (GaloisField p (2*r))
      (Algebra.trace (ZMod p) (GaloisField p (2*r)) x) =
        ∑ i ∈ range (2*r), x^(p^i)

end
end PairStep
