import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod

/-! A periodic approximation to the normalized number of representations.
Only Mathlib is imported. The actual count uses ordered, distinct positive
exponents. The comparison average samples with replacement over a period. -/
namespace Representation
open Finset
open scoped Classical
noncomputable section

def make (x : ℕ × List ℕ) := (1+x.1) :: x.2

def tuples (L : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | j+1 => ((range L) ×ˢ tuples L j).image make

def shift (w : List ℕ) := (w.map fun i => 2^i).sum

def represents (n : ℕ) (w : List ℕ) :=
  w.Nodup ∧ shift w < n ∧ Squarefree (n-shift w)

def actual (k n : ℕ) : ℝ :=
  let L := Nat.log 2 n
  (((tuples L k).filter (represents n)).card:ℝ) / (L:ℝ)^k

def cycle (B T : ℕ) :=
  0 < T ∧ ∀ p : ℕ, p.Prime → 2 < p → p ≤ B → 2^T ≡ 1 [MOD p^2]

def safe (B n : ℕ) (w : List ℕ) :=
  ∀ p : ℕ, p.Prime → 2 < p → p ≤ B → ¬ shift w ≡ n [MOD p^2]

def model (B T k n : ℕ) : ℝ :=
  (((tuples T k).filter (safe B n)).card:ℝ) / (T:ℝ)^k

def negligible (F : ℕ → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X →
    (((Ioc 0 X).filter F).card:ℝ) ≤ C*(X:ℝ)^((423:ℝ)/709+ε)

def claim : Prop :=
  (∀ B : ℕ, ∃ T : ℕ, cycle B T) ∧
  ∃ K : ℕ, 0 < K ∧ ∀ k ≥ K, ∀ η : ℝ, 0 < η →
    ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ T, cycle B T →
      negligible (fun n => Odd n ∧ η < |actual k n - model B T k n|)

end
end Representation
