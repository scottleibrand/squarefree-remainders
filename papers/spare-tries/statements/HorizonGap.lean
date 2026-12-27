import HorizonLabels

namespace FuturePair.Size
open Finset ShiftGap PermanentPlateau Split.Kernel
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {L H k n p i j : ℕ}

open Slide.Cost
variable {f : ℕ → ℕ}

def ray64 (d a : ℕ) := (range 64).filter fun i => i%d = a

lemma rayCover (n p : ℕ) (hp : Allowed p) :
    ∃ a < Fresh.space p, window 64 1 n p ⊆ ray64 (Fresh.space p) a := by
  let T := window 64 1 n p
  by_cases z : T.Nonempty
  · obtain ⟨j,m⟩ := z
    have mj := mem_filter.mp m
    have lj := mem_range.mp mj.1
    refine ⟨j % Fresh.space p, Nat.mod_lt _ (Fresh.positive p), ?_⟩
    intro i mi
    obtain ⟨w,u⟩ := mem_filter.mp mi
    have li := mem_range.mp w
    apply mem_filter.mpr
    refine ⟨w,?_⟩
    rcases lt_trichotomy i j with a|a|a
    · exact (Nat.modEq_iff_dvd' a.le).mpr (Fresh.distance hp a (by omega) u mj.2)
    · exact congrArg (· % Fresh.space p) a
    exact ((Nat.modEq_iff_dvd' a.le).mpr (Fresh.distance hp a (by omega) mj.2 u)).symm
  exact ⟨0,Fresh.positive _,fun i w => (z ⟨i,w⟩).elim⟩

lemma four20 (a : ℕ) : ray64 20 a ⊆ {a,a+20,a+40,a+60} := by
  intro i hi
  simp only [ray64,mem_filter,mem_range] at hi
  simp only [mem_insert,mem_singleton]
  omega
lemma four21 (b : ℕ) : ray64 21 b ⊆ {b,b+21,b+42,b+63} := by
  intro i hi
  simp only [ray64,mem_filter,mem_range] at hi
  simp only [mem_insert,mem_singleton]
  omega

lemma threeSet (a b c : ℕ) : ({a,b,c} : Finset ℕ).card ≤ 3 :=
  (card_insert_le ..).trans (by have := card_insert_le b ({c} : Finset ℕ); simp at this; omega)

lemma fourSet (a b c d : ℕ) : ({a,b,c,d} : Finset ℕ).card ≤ 4 :=
  (card_insert_le ..).trans (Nat.succ_le_succ (threeSet b c d))

/-- Four hits of each would force a common one. -/
theorem overlap64 (a b : ℕ) : (ray64 20 a ∪ ray64 21 b).card ≤ 7 := by
  by_cases h : 4 ≤ a
  · have sub : ray64 20 a ⊆ {a,a+20,a+40} := by
      intro i hi
      simp only [ray64,mem_filter,mem_range] at hi
      simp only [mem_insert,mem_singleton]
      omega
    exact (card_union_le ..).trans (Nat.add_le_add
      ((card_le_card sub).trans (threeSet ..)) ((card_le_card (four21 b)).trans (fourSet ..)))
  by_cases u : 0 < b
  · have sub : ray64 21 b ⊆ {b,b+21,b+42} := by
      intro i hi
      simp only [ray64,mem_filter,mem_range] at hi
      simp only [mem_insert,mem_singleton]
      omega
    exact (card_union_le ..).trans (Nat.add_le_add
      ((card_le_card (four20 a)).trans (fourSet ..)) ((card_le_card sub).trans (threeSet ..)))
  have bb : b = 0 := by omega
  subst b
  have aa : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  apply (card_le_card (union_subset_union (four20 a) (four21 0))).trans
  rcases aa with rfl|rfl|rfl|rfl <;> decide

theorem twoSmall (n : ℕ) : (window 64 1 n 5 ∪ window 64 1 n 7).card ≤ 7 := by
  obtain ⟨a,_,x⟩ := rayCover n 5 (by unfold Allowed; decide)
  obtain ⟨b,_,y⟩ := rayCover n 7 (by unfold Allowed; decide)
  exact (card_le_card (union_subset_union x y)).trans (overlap64 a b)

theorem noRepetition (hp : Allowed p) (a : p ≠ 3) (b : p ≠ 5) (c : p ≠ 7)
    (k : L ≤ 110) (i : ℕ) (lim : i < L) (t : Hit p n (1+i)) (j : ℕ)
    (bound : j < L) (u : Hit p n (1+j)) : i=j := by
  have sep : 110 ≤ Fresh.space p := by unfold Fresh.space;split_ifs <;> omega
  rcases lt_trichotomy i j with l|l|l
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Fresh.distance hp l (by omega) t u)
    omega
  · exact l
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Fresh.distance hp l (by omega) u t)
  omega
#print axioms twoSmall
#print axioms noRepetition
end
end FuturePair.Size
