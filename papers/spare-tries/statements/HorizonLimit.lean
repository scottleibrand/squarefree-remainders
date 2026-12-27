import JointCount

namespace FuturePair.Size
open Finset ShiftGap PermanentPlateau Split.Kernel
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {L H k n p i j : ℕ}

/-- Pure arithmetic. No finite screen needed for this end. -/
theorem tail83 (n : ℕ) : 14 ≤ (rest 83 n).card := by
  have z := account (L:=83) n (by decide)
  have sub : medium 83 n ⊆ (Icc 101 229).filter Nat.Prime := by
    intro p hp
    obtain ⟨m,q,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨m,q⟩
  have t := (card_le_card sub).trans midCount
  rw [show Debt.allowance 83 = 20 by decide] at z
  omega

/-- Extend the 14-position certificate to every larger input.
The new computation is a screen of the first 78 positions up to 2^83. -/
theorem everywhere (old : checks) (prev : jointChecks) (wide : screen 78 83 22)
    (odd : Odd n) (big : 2^64 < n) :
    ∃ L ≤ 83, 2^L < n ∧ 14 ≤ (rest L n).card := by
  by_cases lo : n < 2^80
  · obtain ⟨L,l,fit,x⟩ := fourteen old prev odd big lo
    exact ⟨L,by omega,fit,x⟩
  by_cases hi : 2^83 < n
  · exact ⟨83,le_rfl,hi,tail83 n⟩
  have a : 2^78 < n := by omega
  have b : n < 2^83 := by obtain ⟨v,e⟩ := odd;omega
  have c := wide n odd a b
  have z := account (L:=78) n (by decide)
  rw [show Debt.allowance 78 = 18 by decide] at z
  exact ⟨78,by decide,a,by omega⟩

/-- Holding back some tries loses at most one forced position per try. -/
lemma roll (L k n : ℕ) : (rest L n).card ≤ (rest k n).card + (L-k) := by
  have sub : rest L n ⊆ rest k n ∪ Ico k L := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    rcases lt_or_ge i k with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h,b⟩)
    exact mem_union_right _ (mem_Ico.mpr ⟨h,mem_range.mp a⟩)
  simpa using (card_le_card sub).trans (card_union_le ..)

theorem profile (k n : ℕ) (l : k ≤ 257) :
    k ≤ 49 + Debt.allowance k + (rest k n).card := by
  have sub : medium k n ⊆ (Icc 101 229).filter Nat.Prime := by
    intro p hp
    obtain ⟨m,q,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨m,q⟩
  have t := (card_le_card sub).trans midCount
  have := account n l
  omega

#print axioms tail83
#print axioms everywhere
#print axioms roll
#print axioms profile
end
end FuturePair.Size
