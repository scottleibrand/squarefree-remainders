import ProbeSum
import ProbeStatement
import JointConclusion

/-! In the easy direction only the input one needs an allowance. -/
namespace Probe
open Finset Filter Real
open scoped Classical Topology
noncomputable section
variable {P S : Finset ℕ} {n s W K L X k i b N : ℕ} {ε β C γ : ℝ}
open PowerStatement (U H few)
open ProbeStatement (fails)
open ExceptionQuestion (exceptional)
open ExceptionQuestion (E)
open ProbeStatement (A)

lemma tries (z : exceptional n) : U 1 n = 0 := by
  rw [JointStatement.same,LayerStatement.wins,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro s m
  obtain ⟨t,ok⟩ := mem_filter.mp m
  obtain ⟨l,fit⟩ := mem_filter.mp t
  obtain ⟨e,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp l).2
  rw [sum_singleton] at fit ok
  exact z.2 ⟨e,fit,ok⟩

lemma inclusion (z : exceptional n) (ne : n ≠ 1) : fails n := by
  have big : 8 ≤ n := by
    by_contra! small
    have o := Nat.odd_iff.mp z.1
    rcases (show n = 3 ∨ n = 5 ∨ n = 7 by omega) with rfl|rfl|rfl
    · exact z.2 ⟨1,by decide,by change Squarefree (1:ℕ);exact squarefree_one⟩
    · exact z.2 ⟨2,by decide,by change Squarefree (1:ℕ);exact squarefree_one⟩
    exact z.2 ⟨1,by decide,(by decide : Nat.Prime 5).squarefree⟩
  exact ⟨z.1,1,le_rfl,Nat.le_log_of_pow_le (by decide) big,tries z⟩

theorem original (X : ℕ) : E X ≤ A X + 1 := by
  have sub : (Icc 1 X).filter exceptional ⊆ (Icc 1 X).filter fails ∪ {1} := by
    intro n m
    obtain ⟨l,z⟩ := mem_filter.mp m
    by_cases e : n = 1
    · exact mem_union_right _ (mem_singleton.mpr e)
    exact mem_union_left _ (mem_filter.mpr ⟨l,inclusion z e⟩)
  have b := (card_le_card sub).trans (card_union_le ..)
  rw [card_singleton] at b
  unfold E A
  exact_mod_cast b

#print axioms original

end
end Probe
