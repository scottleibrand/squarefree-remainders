import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

/-! A standalone statement in terms of the squared Möbius function,
an infinite product over primes, a real endpoint and Landau notation.
This file imports only mathlib. -/
namespace PairQuestion
open Finset Filter ArithmeticFunction Asymptotics
open scoped Classical
noncomputable section

def localDensity (h : ℕ) (p : Nat.Primes) : ℝ :=
  1 - (if p.val^2 ∣ h then 1 else 2)/(p.val:ℝ)^2

def series (h : ℕ) : ℝ := ∏' p : Nat.Primes, localDensity h p

def correlation (h : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (moebius n : ℝ)^2 * (moebius (n+h) : ℝ)^2

def fixedShift : Prop :=
  ∀ h : ℕ, 1 ≤ h →
    HasProd (localDensity h) (series h) ∧ 0 < series h ∧
      ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => correlation h x - series h * x)
        =O[atTop] (fun x : ℝ => x ^ (36/65 + ε))

end
end PairQuestion
