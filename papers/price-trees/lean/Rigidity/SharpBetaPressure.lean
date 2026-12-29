import Rigidity.SharpBetaUpdate
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
namespace SharpBeta
variable {L : SplitRows 3} {p : Prices 3}

theorem state (hc : canonicalRows L) {A : SplitSet 3}
    (ha : lowerIdeal L A) (h : 0 ∈ A) :
    lowerPress L A dual = (∑ i ∈ A, exchBase L dual i) -
      ∑ i, (if (1 : Slot 3) ∈ A then exchUpdate L dual 1 (exchUpdate L dual 0 0)
        else exchUpdate L dual 0 0) i := by
  have hs := exchState.zero lowerOrderMax_proof (by decide) hc dual_cone ha dual_sorted
  have ho : ∀ i j, splitAncestor L i j → (1 : Equiv.Perm (Slot 3)) i <
      (1 : Equiv.Perm (Slot 3)) j := fun i j e => e.1
  have hu : exchState L dual 1 A {0} (exchUpdate L dual 0 0) :=
    hs.step exchOneStep_proof (by decide) hc dual_cone ha ho (by
      intro i j _ hj; simp at hj) (by simp)
      (fun i h => (Nat.not_lt_zero i.val h).elim) h
  have he : exchPrefix (1 : Equiv.Perm (Slot 3)) {0} := by
    intro i j h hj
    rw [mem_singleton] at hj
    subst j
    exact (Nat.not_lt_zero i.val h).elim
  have h₂ (i : Slot 3) (hi : (1 : Equiv.Perm (Slot 3)) i < (1 : Equiv.Perm (Slot 3)) 1) :
      i ∈ ({0} : SplitSet 3) := by
    change i < 1 at hi
    fin_cases i <;> norm_num at *
  have ht := exchState.sweep (C := fun _ => exchUpdate L dual 0 0) hu exchOneStep_proof
    (by decide) hc dual_cone ha ho he (by simp) h₂
  rw [←pair_all] at ht
  exact ht.last

theorem first_press (hc : canonicalRows L) : lowerPress L {0} dual = log 3 := by
  rw [state hc first_ideal (by simp)]
  simp only [sum_singleton,mem_singleton,one_ne_zero,↓reduceIte,first_cost,exchBase,
    load_zero,dual_zero]
  ring

theorem full_press (hc : canonicalRows L) : lowerPress L univ dual = log 3 + ratio := by
  rw [state hc full_ideal (mem_univ _),pair_total]
  simp only [mem_univ,↓reduceIte,second_cost,exchBase,load_zero,load_one,dual_zero,dual_one]
  ring

theorem first_value (hc : canonicalRows L) : lowerSurplus L {0} dual = log 3 - 1 := by
  rw [lowerSurplus,first_press hc,sum_singleton,dual_zero]

theorem full_value (hc : canonicalRows L) : lowerSurplus L univ dual = log 3 - 1 := by
  rw [lowerSurplus,full_press hc,pair_total,dual_zero,dual_one]; ring

theorem one_value (hc : canonicalRows L) (p : Prices 3) (hp : 0 ≤ p 0) :
    lowerSurplus L {0} p = p 0 * (log 3 - 1) := by
  let q : Prices 3 := fun i => p 0 * dual i
  have he : ∀ i ∈ ({0} : SplitSet 3), p i = q i := by simp [q]
  rw [lowerSurplus_congr he,lowerSurplus,lowerPress_scale (p:=dual) hp (fun i => rfl),
    first_press hc,sum_singleton]
  simp [q,mul_sub]
end SharpBeta
end
end Rigidity
