import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

/-! FGK, arXiv:1908.00378v3, pp. 2–5. Statements only.
The same finite experiment suffices for each cylinder event.
The window is cut after sampling, with the same law for all exponents. -/
namespace Rigidity
open Finset Filter Real
open scoped Classical Topology
noncomputable section

def logWindow (n : ℕ) (t : ℝ) : Finset ℕ :=
  n.divisors.filter (fun d => t ≤ log d ∧ log d ≤ t + 1)

def delta (n : ℕ) : ℕ := ⨆ t : ℝ, (logWindow n t).card

def ambient (D : ℝ) := Icc 1 ⌊D⌋₊

def atomWeight (S A : Finset ℕ) : ℝ :=
  (∏ i ∈ A, (1 : ℝ) / i) * ∏ i ∈ S \ A, (1 - (1 : ℝ) / i)

def logProb (D : ℝ) (E : Finset ℕ → Prop) : ℝ :=
  ∑ A ∈ (ambient D).powerset, if E A then atomWeight (ambient D) A else 0

def equalSums (k : ℕ) (B : Finset ℕ) : Prop :=
  ∃ (L : Finset (Finset ℕ)) (s : ℕ), k ≤ L.card ∧
    ∀ U ∈ L, U ⊆ B ∧ ∑ i ∈ U, i = s

def fgkEvent (k : ℕ) (c D : ℝ) (A : Finset ℕ) : Prop :=
  equalSums k (A.filter fun i => D ^ c ≤ (i : ℝ))

def treeEvent (k : ℕ) (c D : ℝ) (A : Finset ℕ) : Prop :=
  equalSums k (A.filter fun i => D ^ c < (i : ℝ))

def fgkGood (k : ℕ) (c : ℝ) : Prop :=
  c < 1 ∧ Tendsto (fun D : ℝ => logProb D (fgkEvent k c D)) atTop (𝓝 1)

def treeGood (k : ℕ) (c : ℝ) : Prop :=
  0 < c ∧ c < 1 ∧ Tendsto (fun D : ℝ => logProb D (treeEvent k c D)) atTop (𝓝 1)

def beta (k : ℕ) : ℝ := sSup {c | fgkGood k c}

def treeBeta (k : ℕ) : ℝ := sSup {c | treeGood k c}

-- At k ≥ 2 the ordinary quotient is intended on 0 < β < 1.
-- Use an extended codomain to avoid an unbounded limsup defaulting to zero.
def growthRatio (k : ℕ) : EReal :=
  if k < 2 ∨ beta k = 0 then 0
  else if beta k = 1 then ⊤ else ↑(log k / log (1 / beta k))

def zetaPlus : EReal := limsup growthRatio atTop
def zetaMinus : EReal := liminf growthRatio atTop

-- Index n represents a_{n+1} in (1.1).
def fgkSeq (x : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => 2 + (2 : ℝ) ^ x
  | n + 2 => fgkSeq x (n+1) ^ 2 + fgkSeq x (n+1) ^ x - fgkSeq x n ^ (2*x)

def rootEquation (x : ℝ) : Prop :=
  x ∈ Set.Icc (0 : ℝ) (1/3) ∧
  Tendsto (fun n : ℕ => log (fgkSeq x (n+1)) / 2 ^ n) atTop (𝓝 (1 / (1 - x/2)))

def etaFGK (x : ℝ) := log 2 / log (2 / x)

-- Parameterized by the root. No choice function on a possibly empty set.
def conjectureOneAt (x : ℝ) : Prop :=
  zetaPlus = zetaMinus ∧ zetaMinus = ↑(etaFGK x)

def conjectureOne : Prop := ∃ x, rootEquation x ∧ conjectureOneAt x

end
end Rigidity
