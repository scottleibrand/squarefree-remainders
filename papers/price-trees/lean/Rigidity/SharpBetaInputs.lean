import Rigidity.LowerOrderSeries
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}

/-- Sequential prices with exact, unperturbed prefix targets. -/
structure SharpSeries (L : SplitRows k) (τ : Equiv.Perm (Slot k)) (p : Prices k) : Prop where
  cone : lowerCone L p
  base : ∀ i, 1 ≤ p i
  edge : ∀ i j, directSplit L i j → p j ≤ 50*p i
  stage : ∀ n ≤ k-1, lowerSurplus L (lowerPrefix τ n) p = if n = 0 then 0 else 1
  chronology : lowerOrder L τ

def sharpSuper (L : SplitRows k) (p : Prices k) : Prop :=
  ∀ A : SplitSet k, lowerIdeal L A → A.Nonempty → 1 ≤ lowerSurplus L A p

end
end Rigidity
