import Rigidity.FGK
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset

/-! Statements for FGK §1.4 and endpoint Theorem 1.1.
A union of cycles is an invariant set of letters, including any selected fixed points.
Degree-r monics are enumerated by all coefficient vectors of length r. -/
namespace Rigidity
open Finset Filter Real Polynomial
open scoped Classical Topology
noncomputable section

def fraction {α : Type} (S : Finset α) (E : α → Prop) : ℝ :=
  ((S.filter E).card : ℝ) / S.card

def densityOne (E : ℕ → Prop) : Prop :=
  Tendsto (fun X : ℕ => fraction (Icc 1 X) E) atTop (𝓝 1)

def permDelta {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (range (n+1)).sup fun r =>
    (univ.filter (fun S : Finset (Fin n) => S.card = r ∧ ∀ i ∈ S, σ i ∈ S)).card

def monicByCoeffs (F : Type) [Field F] (r : ℕ) :
    (Fin r → F) ≃ {p : F[X] // p.Monic ∧ p.natDegree = r} :=
  ((monicEquivDegreeLT r).trans (degreeLTEquiv F r).toEquiv).symm

def polyDelta {F : Type} [Field F] [Fintype F] (p : F[X]) : ℕ :=
  (range (p.natDegree+1)).sup fun r =>
    (univ.filter (fun v : Fin r → F => (monicByCoeffs F r v).val ∣ p)).card

def coeffDelta (F : Type) [Field F] [Fintype F] (n : ℕ) (v : Fin n → F) : ℕ :=
  polyDelta (monicByCoeffs F n v).val

def integerUpper (z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → densityOne (fun n => (delta n : ℝ) ≤ (log (log n)) ^ (z + ε))

def permUpper (z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    1 - ε ≤ fraction univ (fun σ : Equiv.Perm (Fin n) =>
      (permDelta σ : ℝ) ≤ log n ^ (z + ε))

/-- Uniform interpretation of "sufficiently large in terms of ε".
Only monic divisors count. Otherwise even constants give q-1 choices. -/
def polyUpper (z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (F : Type) [Field F] [Fintype F],
    1 - ε ≤ fraction univ (fun v : Fin n → F =>
      (coeffDelta F n v : ℝ) ≤ log n ^ (z + ε))

/-- Alternative reading in which the starting degree can depend on the field. -/
def polyUpperFixed (z : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    1 - ε ≤ fraction univ (fun v : Fin n → F =>
      (coeffDelta F n v : ℝ) ≤ log n ^ (z + ε))

def conjectureTwoAt (z : ℝ) : Prop := integerUpper z ∧ permUpper z ∧ polyUpper z

def conjectureTwo : Prop := ∃ z : ℝ, zetaPlus = ↑z ∧ conjectureTwoAt z

def normalExponent (z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → densityOne (fun n =>
    (log (log n)) ^ (z - ε) ≤ (delta n : ℝ) ∧
      (delta n : ℝ) ≤ (log (log n)) ^ (z + ε))

structure DeltaLaw where
  prob : (ℕ → Prop) → ℝ
  mean : ℝ

def observe {α : Type} (S : Finset α) (f : α → ℕ) : DeltaLaw :=
  ⟨fun E => fraction S (fun x => E (f x)), (∑ x ∈ S, (f x : ℝ)) / S.card⟩

def integerLaw (n : ℕ) := observe (Icc 1 n) delta
def permLaw (n : ℕ) := observe (univ : Finset (Equiv.Perm (Fin n))) permDelta
def polyLaw (F : Type) [Field F] [Fintype F] (n : ℕ) := observe univ (coeffDelta F n)

def allModels (n : ℕ) (P : ℝ → DeltaLaw → Prop) : Prop :=
  P (log (log n)) (integerLaw n) ∧ P (log n) (permLaw n) ∧
    ∀ (F : Type) [Field F] [Fintype F], P (log n) (polyLaw F n)

def tightOrder (z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ n : ℕ in atTop,
    allModels n fun T L =>
      1-ε ≤ L.prob (fun d => c * T^z ≤ (d : ℝ) ∧ (d : ℝ) ≤ C * T^z)

def meanOrder (z : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ n : ℕ in atTop,
    allModels n fun T L => c * T^(1+z) ≤ L.mean ∧ L.mean ≤ C * T^(1+z)

def meanExponent (z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    allModels n fun T L => T^(1+z-ε) ≤ L.mean ∧ L.mean ≤ T^(1+z+ε)

def weakTail (z : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, allModels n fun T L =>
    ∀ v : ℝ, 0 < v → L.prob (fun d => v < (d : ℝ)) ≤ C * min 1 (T^z/v)

def endpointExponent : EReal := ⨆ k : {k : ℕ // 2 ≤ k}, growthRatio k.val

def endpointMain : Prop :=
  ∃ z : ℝ, endpointExponent = ↑z ∧ zetaPlus = ↑z ∧ zetaMinus = ↑z ∧
    tightOrder z ∧ meanOrder z ∧ weakTail z
end
end Rigidity
