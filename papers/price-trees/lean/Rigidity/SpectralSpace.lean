import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The transfer operator on a compact state space. The finite trial
functions below avoid exchanging infinite sums and external integrals. -/
namespace Rigidity
open Finset Real
open scoped Classical Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] (T : Bool → C(X,X)) (r : Bool → C(X,ℝ))

def spectralStep (s : ℝ) (f : X → ℝ) (x : X) :=
  ∑ i : Bool, (r i x)^(-s) * f (T i x)

def spectralPower (s : ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 1
  | n+1 => spectralStep T r s (spectralPower s n)

def spectralMax (s : ℝ) (n : ℕ) :=
  sSup (Set.range (spectralPower T r s n))

def spectralDual (s : ℝ) :=
  sInf {b : ℝ | ∃ f : C(X,ℝ), (∀ x, 0 < f x) ∧ ∀ x, spectralStep T r s f x ≤ b*f x}

def SpectralBounds (d : ℝ) :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ (∀ n, ∃ x, c ≤ spectralPower T r d n x) ∧
    ∀ n x, spectralPower T r d n x ≤ C*((n:ℝ)+1)

def spectralTest (d : ℝ) :=
  (∀ f : C(X,ℝ), (∀ x, 0 < f x) → ∃ x, f x ≤ ∑ i, (r i x)^(-d) * f (T i x)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ f : C(X,ℝ), (∀ x, 0 < f x) ∧
    ∀ x, (∑ i, (r i x)^(-d) * f (T i x)) ≤ (1+ε)*f x)

end
end Rigidity
