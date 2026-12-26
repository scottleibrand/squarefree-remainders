import ScreenStatement
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! An exact finite recurrence. The table is indexed by length, weight
and one residue. The query at a given bound uses just one recursive
branch per binary position. Its correctness requires no limiting law. -/
namespace DigitDPStatement
open Finset PowerStatement JointStatement LayerStatement ScreenStatement
open scoped Classical
noncomputable section
variable {M : ℕ} [NeZero M]

def table (P : ZMod M → Prop) : ℕ → ℕ → ZMod M → ℕ
  | 0, k, x => if k = 0 ∧ P x then 1 else 0
  | _+1, 0, x => if P x then 1 else 0
  | h+1, k+1, x => table P h (k+1) x + table P h k (x-2^(h+1))

def query (P : ZMod M → Prop) : ℕ → ℕ → ℕ → ℕ
  | 0, k, n => if 0 < n then table P 0 k n else 0
  | h+1, 0, n => if 0 < n then table P (h+1) 0 n else 0
  | h+1, k+1, n =>
    if 2^(h+1) < n then table P h (k+1) n + query P h k (n-2^(h+1))
    else query P h (k+1) n

def exactness : Prop :=
  ∀ M : ℕ, ∀ [NeZero M], ∀ P : ZMod M → Prop, ∀ h k : ℕ,
    (∀ x : ZMod M, table P h k x = ((powersetCard k (Ioc 0 h)).filter
      (fun s => P (x - ∑ e ∈ s, (2:ZMod M)^e))).card) ∧
    (∀ n : ℕ, query P h k n = ((trials h k n).filter
      (fun s => P (↑(n - ∑ e ∈ s, (2:ℕ)^e)))).card)

def distribution : Prop :=
  ∀ M : ℕ, ∀ [NeZero M], Odd M → ∀ η : ℝ, 0 < η → ∃ K : ℕ, 0 < K ∧
    ∀ h k n : ℕ, 2^h ≤ n → K ≤ k → k+K ≤ h → 0 < (trials h k n).card ∧
      ∀ P : ZMod M → Prop,
        |(query P h k n:ℝ)/(trials h k n).card -
          ((univ.filter P).card:ℝ)/M| ≤ η

end
end DigitDPStatement
