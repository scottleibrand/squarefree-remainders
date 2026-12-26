import DyadicLawStatement
import PrimeLawStatement

/-! Zero successes is a discontinuous test. These formulas count the actual
event, including a single exceptional successful choice. -/
namespace ZeroStatement
open Finset Filter Real PowerStatement ScreenStatement DyadicStatement
open PrimeLawStatement (period retain)
open scoped Classical Topology
noncomputable section

def yes (P : Prop) : ℝ := if P then 1 else 0

def loss (B : ℕ) := 1 - (8/π^2)/retain B
def miss (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :=
  let s := f (n % period B)
  s < n ∧ hitAbove B (n-s)

/-- The choice may use every retained residue and may change with the block. -/
def selection : Prop :=
  ∀ B C h : ℕ, 2 ≤ B → B ≤ C → ∀ f : ℕ → ℕ,
    block h (fun n => yes (miss B f n)) ≤
      loss B + period C / (2:ℝ)^h + 4 * period B / (C:ℝ)

def layer (j r : ℕ) := powersetCard r (Ioc 0 j)
def sumAt (s : Finset ℕ) := ∑ a ∈ s, (2:ℕ)^a
def avoids (B x : ℕ) (s : Finset ℕ) :=
  ∀ p : ℕ, p.Prime → 2 < p → p ≤ B → ¬sumAt s ≡ x [MOD p^2]

def earlyModel (B T r : ℕ) :=
  DyadicLaw.avg (period B) (fun x =>
    yes (¬∃ s ∈ layer (r*T) r, avoids B x s))

def lateModel (B T r : ℕ) :=
  let d := r+1
  let j := d*T
  DyadicLaw.avg (2^j) (fun b => DyadicLaw.avg (period B) (fun x =>
    yes (¬∃ s ∈ layer j d, b < sumAt s ∧ avoids B x s)))

def early (r h : ℕ) := block h (fun n => yes (U r n = 0))
def late (r h : ℕ) := block h (fun n => yes (U (h-r) n = 0))

/-- One finite set of odd prime squares obstructs every possible choice. -/
def obstructs (r : ℕ) :=
  ∃ B x : ℕ, ∀ s : Finset ℕ, s.card = r → (∀ i ∈ s, 0 < i) →
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ B ∧ sumAt s ≡ x [MOD p^2]

def limits : Prop :=
  ∀ r : ℕ, 0 < r → ∃ a b : ℝ,
    Tendsto (early r) atTop (𝓝 a) ∧ Tendsto (late r) atTop (𝓝 b) ∧
    (∀ B T, 2 ≤ B → Representation.cycle B T →
      earlyModel B T r ≤ a ∧ a ≤ earlyModel B T r + loss B ∧
      lateModel B T r ≤ b ∧ b ≤ lateModel B T r + loss B) ∧
    a / 2^(r+1) ≤ b ∧ b ≤ a ∧ (0 < a ↔ obstructs r) ∧ (0 < b ↔ obstructs r)

def conclusion := selection ∧ limits
end
end ZeroStatement
