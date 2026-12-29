import Rigidity.LowerQuantProduct
import Rigidity.Entropy
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

variable {E : X → X → Prop}

theorem lower_block_pos (p : HistoryLaw X) (he : Equivalence E)
    {x : X} (hx : 0 < p.mass x) : 0 < blockMass p.mass E x := by
  refine sum_pos' (fun y _ => ?_) ⟨x,mem_univ _,?_⟩
  · split <;> simp [p.nonneg]
  simp [he.refl x,hx]

def lowerPost (p : HistoryLaw X) (E : X → X → Prop) (x : X) : HistoryLaw X where
  mass := fun y => if 0 < blockMass p.mass E x then
    if E x y then p.mass y / blockMass p.mass E x else 0 else p.mass y
  nonneg := by
    intro y
    split
    · split
      · exact div_nonneg (p.nonneg y) (by positivity)
      exact le_rfl
    exact p.nonneg y
  total := by
    by_cases h : 0 < blockMass p.mass E x
    · simp only [h,↓reduceIte]
      convert div_self h.ne' using 1
      conv_rhs => lhs; unfold blockMass
      rw [div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun y _ => by split <;> simp [div_eq_mul_inv]
    simp [h,p.total]

theorem lower_post_entry (p : HistoryLaw X) (he : Equivalence E)
    {x : X} (hx : 0 < p.mass x) (y : X) :
    (lowerPost p E x).mass y = if E x y then p.mass y / blockMass p.mass E x else 0 := by
  simp [lowerPost,lower_block_pos p he hx]

theorem lower_post_source (p : HistoryLaw X) (he : Equivalence E)
    {x y : X} (hx : 0 < p.mass x) (hy : 0 < (lowerPost p E x).mass y) :
    E x y ∧ 0 < p.mass y := by
  rw [lower_post_entry p he hx] at hy
  split at hy
  · exact ⟨by assumption,(div_pos_iff_of_pos_right (lower_block_pos p he hx)).mp hy⟩
  exact (lt_irrefl _ hy).elim

theorem lower_post_balance (p : HistoryLaw X) (he : Equivalence E)
    (x y : X) : p.mass x * (lowerPost p E x).mass y =
      p.mass y * (lowerPost p E y).mass x := by
  rcases (p.nonneg x).eq_or_lt with h|hx
  · simp [lowerPost,←h]
  rcases (p.nonneg y).eq_or_lt with h|hy
  · simp [lowerPost,←h]
  rw [lower_post_entry p he hx,lower_post_entry p he hy]
  by_cases hh : E x y
  · simp only [hh,he.symm hh,↓reduceIte,blockMassEq p.mass E he hh]
    ring
  simp [hh, show ¬ E y x from fun h => hh (he.symm h)]

theorem lower_balance_tower (p : HistoryLaw X) (q : X → HistoryLaw X)
    (h : ∀ x y, p.mass x * (q x).mass y = p.mass y * (q y).mass x) (f : X → ℝ) :
    lowerAvg p (fun x => lowerAvg (q x) f) = lowerAvg p f := by
  simp only [lowerAvg,mul_sum,←mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [h _ y]
  rw [←sum_mul,←mul_sum,(q y).total,mul_one]

variable {Ω : I → Type} [∀ i, Fintype (Ω i)]

theorem lower_product_tower (p : ∀ i, HistoryLaw (Ω i)) (R : ∀ i, Ω i → Ω i → Prop)
    (hr : ∀ i, Equivalence (R i)) (f : (∀ i, Ω i) → ℝ) :
    lowerAvg (lowerPi p) (fun x =>
      lowerAvg (lowerPi (fun i => lowerPost (p i) (R i) (x i))) f) =
      lowerAvg (lowerPi p) f := by
  refine lower_balance_tower _ _ (fun x y => ?_) _
  simp only [lowerPi,independentMass,←prod_mul_distrib]
  exact prod_congr rfl fun i _ => lower_post_balance _ (hr i) _ _

end
end Rigidity
