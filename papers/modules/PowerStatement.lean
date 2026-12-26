import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! The main assertions in one file, independent of the proof project.
U k n counts decreasing lists. Its finiteness is part of the conclusion. -/

namespace PowerStatement
open Real Finset
open scoped Classical
noncomputable section

def admissible (k n : ℕ) (w : List ℕ) :=
  let s := (w.map (fun e => 2^e)).sum
  w.length = k ∧ w.Pairwise (· > ·) ∧ (∀ e ∈ w, 0 < e) ∧
    s < n ∧ Squarefree (n-s)

def U (k n : ℕ) := Nat.card {w : List ℕ // admissible k n w}
def H (n : ℕ) := Nat.log 2 n
def d (k n : ℕ) := if 4 ∣ n then k-1 else k

def few (P : ℕ → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X →
    (((Ioc 0 X).filter P).card:ℝ) ≤ C*(X:ℝ)^((423:ℝ)/709+ε)

def sparseLaw : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℕ, 1 < K ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    few (fun n => ∃ k ≥ K, (k:ℝ) ≤ ρ*H n ∧
      η < |(U k n:ℝ) / (H n).choose (d k n) - 8/π^2|)

def plenty : Prop :=
  ∃ K : ℕ, 1 < K ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    few (fun n => ∃ k ≥ K, (k:ℝ) ≤ ρ*H n ∧
      (U k n:ℝ) < (4/π^2) * (H n).choose (d k n))

def law : Prop :=
  ∃ K : ℕ, 1 < K ∧ ∃ F : ℕ → ℕ → ℝ,
    (∀ η : ℝ, 0 < η → ∃ q : ℕ, 0 < q ∧ ∃ g : ℕ → ℕ → ℝ,
      ∀ k ≥ K, ∀ n : ℕ, 0 < n → g k (n+q) = g k n ∧ |g k n - F k n| ≤ η) ∧
    (∀ η : ℝ, 0 < η → ∃ J : ℕ, ∀ k ≥ J, ∀ n : ℕ, 0 < n → |F k n - 8/π^2| ≤ η) ∧
    (∀ η : ℝ, 0 < η → few (fun n => ∃ k ≥ K,
      η < |((d k n).factorial:ℝ)*U k n / (H n:ℝ)^(d k n) -
        F k n * (((H n).descFactorial (d k n):ℝ) / (H n:ℝ)^(d k n))|))

def conclusion : Prop :=
  (∀ k n, Finite {w : List ℕ // admissible k n w}) ∧
  (∀ m : ℕ, Odd m → ∀ k : ℕ, U k (2*m) = U k m ∧ U (k+1) (2*m+2) = U k m) ∧
  sparseLaw ∧ plenty ∧ law

end
end PowerStatement
