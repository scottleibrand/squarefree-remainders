import Rigidity.HistorySum
import Rigidity.StageInputs

/-! Tree-transfer with a finite alphabet of stage laws and equivalence
relations. The cost estimates are deterministic, before the fractional
power, the sum over histories and the correction probability. -/
namespace Rigidity
open Filter Finset Real
open scoped Classical
noncomputable section

variable {k : ℕ}

structure CellAlphabet (k : ℕ) where
  size : ℕ
  law : Fin size → HistoryLaw (BitColumn k)
  rel : Fin size → BitColumn k → BitColumn k → Prop
  eqv : ∀ i, Equivalence (rel i)

/-- Positions in jump cells can be labelled by the universal relation.
The code records a bounded multiplicity and one nonnegative bin per edge.
The parameter m cannot grow with D, the range n can. -/
def countedGrid (L : SplitRows k) (Z : CellAlphabet k) (N : Fin (k-1) → ℕ)
    (D δ A : ℝ) (m : ℕ) (S : Finset ℕ)
    (test : ℝ → ℝ → (ℕ → Fin Z.size) → Prop) : Prop :=
  ∃ (G : Finset ℕ → Prop) (μ : GridMarkLaw k) (I : Type) (_ : Fintype I)
      (counts : HistoryLaw I) (P : I → HistoryBatch L μ G)
      (H : Type) (_ : Fintype H) (n : ℕ) (j : H ↪ Fin m × (Fin (k-1) → Fin n))
      (q T : H → ℝ) (label : H → ℕ → Fin Z.size),
    logProb D (fun X => ¬ G (X ∩ S)) ≤ δ/2 ∧
    (∀ B ⊆ S, G B → ∀ x ∈ markedSupport L μ B, boundedBox N x) ∧
    historyDisintegration D S counts P ∧
    (∀ i a, (P i).sample a ⊆ S) ∧
    (∀ u, 0 ≤ q u) ∧ (∀ u, q u ≤ exp (A - T u)) ∧
    (∀ i, (P i).good → historyCover (P i) q (fun u x => Z.rel (label u x))) ∧
    (∀ u x, x ∈ S → μ.historyLabel x = Z.law (label u x)) ∧
    ∀ u, test (log (gridVolume N) - T u) (∑ i, ((j u).2 i).val : ℝ) (label u)

def pricedGrid (L : SplitRows k) (Z : CellAlphabet k) (N : Fin (k-1) → ℕ)
    (D δ σ ε A E : ℝ) (m : ℕ) (S : Finset ℕ) : Prop :=
  countedGrid L Z N D δ A m S fun gap bins label =>
    gap + ε*bins - E ≤
      (1-σ)*∑ x ∈ S, partitionEntropy (Z.law (label x)).mass (Z.rel (label x)) / x

/-- No moment bound, asymptotic hit probability, or entropy-to-events
implication occurs in a cell schedule. The window widths may be requested
after fixing the common constants and before choosing J. -/
def cellSchedule (L : SplitRows k) (b : ℝ) : Prop :=
  ∃ (Z : CellAlphabet k) (σ : ℝ), 0 < σ ∧ σ < 1 ∧
    ∀ δ : ℝ, 0 < δ → ∃ (ε A E : ℝ) (m : ℕ), 0 < ε ∧
    ∀ α : ℝ, 0 < α → ∀ J : ℕ, ∀ᶠ D : ℝ in atTop, ∃ S : ℕ → Finset ℕ, Monotone S ∧
      (∀ j, S j ⊆ (ambient D).filter fun n => D ^ b < (n : ℝ)) ∧
      ∀ j < J, ∃ N : Fin (k-1) → ℕ,
        (∀ i, 0 < N i) ∧ gridLarge N α ∧ gridDisjoint N ∧
        Disjoint (S j) (gridWindows N) ∧ gridWindows N ⊆ S (j+1) ∧
        pricedGrid L Z N D δ σ ε A E m (S j)

def prefixRows {r : ℕ} (L : SplitRows k) (V : Fin (r+1) → RowSpace k) : Prop :=
  ∃ n : Fin (r+1) → ℕ, ∀ j x,
    x ∈ V j ↔ ∀ i : Fin (k-1), n j ≤ i.val → x (L.left i) = x (L.right i)

def cutRowAssemblies : Prop :=
  ∀ (B : ℝ) (T : BinaryTree), rootCut B T →
    ∃ (r : ℕ) (F : EntropyFlag (leafCount T) r) (L : SplitRows (leafCount T)),
      prefixRows L F.V ∧ Nonempty (CutAssembly F B)

def strictToCells : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (r : ℕ) (F : EntropyFlag k r) (L : SplitRows k) (b : ℝ),
    prefixRows L F.V → fullStrictEntropy F b → cellSchedule L b

end
end Rigidity
