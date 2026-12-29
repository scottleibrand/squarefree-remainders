import Rigidity.Positions
import Rigidity.TreeEntropy

/-! Interface between real scales, integer cells and rational pivot
histories. Natural numbers g label the cells (exp(g-1), exp g].
An absent pivot has grade zero. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k r : ℕ}

def gradeCount {d : ℕ} (a : Fin d → ℕ) (g : ℕ) : ℕ :=
  (univ.filter fun i => g ≤ a i).card

def stageCost (F : EntropyFlag k r) (b : ℝ) (i : Fin (r+1)) :=
  stageLength F b i + reserve b i

structure CellBands (F : EntropyFlag k r) (L : SplitRows k) (b τ δ D : ℝ)
    (S : Finset ℕ) (N : Fin (k-1) → ℕ) (E : ℝ) where
  Q : ℝ
  positive : 0 < Q
  c : ℕ → ℕ
  stage : ℕ → Fin (r+1)
  cells : Fin (r+1) → Finset ℕ
  high : Fin (k-1) → ℕ
  n : Fin (r+1) → ℕ
  W : ℝ
  M : ℕ → ℝ
  K : ℝ
  A : ℝ
  hW : 0 < W
  hK : 0 < K
  ordered : Antitone high
  grades : Antitone stage
  spaces : ∀ i, F.V i = rowSpace L (n i)
  dimensions : ∀ i, n i ≤ k-1
  live : ∀ x ∈ S, 1 < x ∧ 0 < c x ∧ c x ∈ cells (stage (c x))
  atCell : ∀ i, ∀ g ∈ cells i, 0 < g ∧ stage g = i ∧
    ∀ a : Fin (k-1), a.val < n i ↔ g ≤ high a
  upper : ∀ x ∈ S, (x:ℝ) ≤ exp (c x)
  scale : ∀ i, 4*(k:ℝ)*exp (high i) ≤ δ*N i
  count : ∑ x ∈ S, (1:ℝ)/x ≤ (δ/4)*W
  compare : ∀ i ∈ S, ∀ j ∈ S, c i = c j → (i:ℝ)-1 ≤ K*((j:ℝ)-1)
  size : ∀ i ∈ S, 0 < M (c i) ∧
    W + ((k-1 : ℕ)+1:ℝ)*(M (c i)+1) ≤ ((S.filter fun z => c z = c i).card:ℝ)
  rate : ∀ i ∈ S, K / M (c i) ≤ exp (A - (c i:ℝ))
  weights : ∀ i, ∀ a : Fin (k-1) → ℕ, (∀ j, a j ≤ high j) →
    let C := (cells i).filter (fun g => g ∉ Set.range a)
    0 < C.card ∧ ∀ g ∈ C, (1-τ)*Q*stageLength F b i / C.card ≤
      ∑ x ∈ S.filter (fun x => c x = g), (1:ℝ)/x
  price : ∀ a : Fin (k-1) → ℕ, (∀ j, a j ≤ high j) →
    max (log (gridVolume N) - ∑ j, (a j:ℝ)) (∑ j, ((high j - a j : ℕ):ℝ)) ≤
    Q * (∑ i, let C := (cells i).filter (fun g => g ∉ Set.range a); (∑ g ∈ C, stageCost F b i * ((n i - gradeCount a g : ℕ):ℝ)) / C.card) + E

def fullBands : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (r : ℕ) (F : EntropyFlag k r) (L : SplitRows k) (b : ℝ),
    prefixRows L F.V → 0 < b → b < F.time (Fin.last r) → F.time 0 < 1 →
    F.V (Fin.last r) = ⊤ → ∀ τ : ℝ, 0 < τ → τ < 1 →
    ∀ δ : ℝ, 0 < δ → ∃ A E : ℝ, 0 ≤ A ∧
    ∀ α : ℝ, 0 < α → ∀ J : ℕ, ∀ᶠ D : ℝ in Filter.atTop, ∃ S : ℕ → Finset ℕ, Monotone S ∧
      (∀ j, S j ⊆ (ambient D).filter fun n => D ^ b < (n : ℝ)) ∧
      ∀ j < J, ∃ N : Fin (k-1) → ℕ,
        (∀ i, 0 < N i) ∧ gridLarge N α ∧ gridDisjoint N ∧
        Disjoint (S j) (gridWindows N) ∧ gridWindows N ⊆ S (j+1) ∧
        ∃ R : CellBands F L b τ δ D (S j) N E, R.A = A

end
end Rigidity
