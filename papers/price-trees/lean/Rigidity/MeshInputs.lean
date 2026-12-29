import Rigidity.CellInputs
import Rigidity.FlagMargin

/-! Harmonic domination of a finite mixture of nested subflags.
The variable f may be ANY nonnegative test of a probability table
and binary relation. No entropy or moment inequality is specified. -/
namespace Rigidity
noncomputable section
open Filter Finset
variable {k r : ℕ}

def meshTest (F : EntropyFlag k r) (b : ℝ) (Z : CellAlphabet k) (S : Finset ℕ)
    (τ E gap bins : ℝ) (label : ℕ → Fin Z.size) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (W : J → Fin (r+1) → RowSpace k),
    (∀ j, 0 ≤ w j) ∧ (∀ j, subflagTest F (W j)) ∧
    gap ≤ (∑ j, w j * flagPrice F (W j) b) + E ∧
    bins ≤ (∑ j, w j * flagPrice F (W j) b) + E ∧
    ∀ f : (BitColumn k → ℝ) → (BitColumn k → BitColumn k → Prop) → ℝ,
      (∀ p R, 0 ≤ f p R) →
      (1-τ)*(∑ j, w j * ∑ i, stageLength F b i *
        f (F.law i) (fun x y => liftBits x - liftBits y ∈ W j i)) ≤
        ∑ x ∈ S, f (Z.law (label x)).mass (Z.rel (label x)) / x

def meshSchedule (F : EntropyFlag k r) (L : SplitRows k) (b : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → τ < 1 → ∃ Z : CellAlphabet k,
    ∀ δ : ℝ, 0 < δ → ∃ (A E : ℝ) (m : ℕ),
    ∀ α : ℝ, 0 < α → ∀ J : ℕ, ∀ᶠ D : ℝ in atTop, ∃ S : ℕ → Finset ℕ, Monotone S ∧
      (∀ j, S j ⊆ (ambient D).filter fun n => D ^ b < (n : ℝ)) ∧
      ∀ j < J, ∃ N : Fin (k-1) → ℕ,
        (∀ i, 0 < N i) ∧ gridLarge N α ∧ gridDisjoint N ∧
        Disjoint (S j) (gridWindows N) ∧ gridWindows N ⊆ S (j+1) ∧
        countedGrid L Z N D δ A m (S j) (meshTest F b Z (S j) τ E)

def splitMesh : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (r : ℕ) (F : EntropyFlag k r) (L : SplitRows k) (b : ℝ),
    prefixRows L F.V → 0 < b → b < F.time (Fin.last r) → F.time 0 < 1 →
    F.V (Fin.last r) = ⊤ → meshSchedule F L b

end
end Rigidity
