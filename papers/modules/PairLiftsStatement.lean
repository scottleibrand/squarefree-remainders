import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Prime-square roots counted as representatives, without a
nonvanishing assumption at every point of the prime field. -/
namespace PairLifts
open Polynomial Finset

def roots (F : ℤ[X]) (v : ℕ) : Finset ℕ :=
  (range (v^2)).filter (fun a => (v:ℤ)^2 ∣ F.eval a)

def primes (V : ℕ) : Finset ℕ :=
  (Ioc V (2*V)).filter Nat.Prime

end PairLifts
