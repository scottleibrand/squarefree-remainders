import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LocalLaw
open Finset
open scoped Classical
noncomputable section

def compatible (s : Finset ℕ) (d a : ℕ → ℕ) :=
  ∀ i ∈ s, ∀ j ∈ s, a i ≡ a j [MOD Nat.gcd (d i) (d j)]

def avoidCount (s : Finset ℕ) (d a : ℕ → ℕ) (T : ℕ) :=
  ((range T).filter fun x => ∀ i ∈ s, ¬ x ≡ a i [MOD d i]).card

def graphCount (s : Finset ℕ) (d a : ℕ → ℕ) (T : ℕ) : ℝ :=
  ∑ j ∈ s.powerset, if compatible j d a then
    (-1:ℝ)^j.card * ((T / (j.lcm d) : ℕ) : ℝ) else 0

def graphClaim : Prop :=
  ∀ s : Finset ℕ, ∀ d a : ℕ → ℕ, ∀ T : ℕ,
    (∀ i ∈ s, 0 < d i) → s.lcm d ∣ T → (avoidCount s d a T:ℝ) = graphCount s d a T

end
end LocalLaw
