import Rigidity.MeshInputs

/-! One-stage data for the direct transfer. At each stage sample a single
integer in a cell without a jump. The law of the mark and equivalence
relation are matched literally. No mixture of flags is supplied. -/
namespace Rigidity
open Finset Filter
noncomputable section
variable {k r : ℕ}

def sliceCost (F : EntropyFlag k r) (b : ℝ) (i : Fin (r+1)) (U : RowSpace k) :=
  (stageLength F b i + reserve b i) * rankCost F (fun _ => U) i

def sliceTest (F : EntropyFlag k r) (b : ℝ) (Z : CellAlphabet k) (S : Finset ℕ)
    (τ E gap bins : ℝ) (label : ℕ → Fin Z.size) : Prop :=
  ∃ (X : Fin (r+1) → Type) (_ : ∀ i, Fintype (X i))
      (a : (Σ i, X i) ↪ ℕ) (p : ∀ i, X i → ℝ) (U : ∀ i, X i → RowSpace k) (K : ℝ),
    0 ≤ K ∧ (∀ i x, 0 ≤ p i x) ∧ (∀ i, ∑ x, p i x = 1) ∧
    (∀ i x, diagonalLine k ≤ U i x ∧ U i x ≤ F.V i) ∧
    (∀ i j, i < j → ∀ x y, U i x ≤ U j y) ∧
    (∀ i x, let n := a ⟨i,x⟩
      n ∈ S ∧ (1-τ)*K*stageLength F b i*p i x ≤ 1/(n:ℝ) ∧
      (Z.law (label n)).mass = F.law i ∧
      Z.rel (label n) = (fun s t => liftBits s - liftBits t ∈ U i x)) ∧
    max gap bins ≤ K * (∑ i, ∑ x, p i x * sliceCost F b i (U i x)) + E

def sliceSchedule (F : EntropyFlag k r) (L : SplitRows k) (b : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → τ < 1 → ∃ Z : CellAlphabet k,
    ∀ δ : ℝ, 0 < δ → ∃ (A E : ℝ) (m : ℕ),
    ∀ α : ℝ, 0 < α → ∀ J : ℕ, ∀ᶠ D : ℝ in atTop, ∃ S : ℕ → Finset ℕ, Monotone S ∧
      (∀ j, S j ⊆ (ambient D).filter fun n => D ^ b < (n : ℝ)) ∧
      ∀ j < J, ∃ N : Fin (k-1) → ℕ,
        (∀ i, 0 < N i) ∧ gridLarge N α ∧ gridDisjoint N ∧
        Disjoint (S j) (gridWindows N) ∧ gridWindows N ⊆ S (j+1) ∧
        countedGrid L Z N D δ A m (S j) (sliceTest F b Z (S j) τ E)

def splitSlices : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (r : ℕ) (F : EntropyFlag k r) (L : SplitRows k) (b : ℝ),
    prefixRows L F.V → 0 < b → b < F.time (Fin.last r) → F.time 0 < 1 →
    F.V (Fin.last r) = ⊤ → sliceSchedule F L b

end
end Rigidity
