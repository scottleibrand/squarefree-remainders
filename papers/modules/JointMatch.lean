import JointRelative
import Mathlib.Data.Finset.Sort

/-! A subset and its decreasing list count the same trial exactly once.
Keep both denominators explicit even when the input is even. -/
namespace JointCounts
open Finset PowerCounts BinaryLayer AllMultipleQuestion
open scoped Classical
noncomputable section
variable {k n h d m : ℕ}

lemma sum_of_list {w : List ℕ} (hw : w.Nodup) :
    value w.toFinset = MultipleQuestion.value w := by
  rw [value,List.sum_toFinset _ hw]
  rfl

theorem exact (k n : ℕ) : count k n = success k n := by
  rw [count,success,LayerStatement.wins_eq]
  apply card_bij (fun w _ => w.toFinset)
  · intro w hw
    obtain ⟨_,len,_,lt,sq⟩ := choice.mp hw
    obtain ⟨sz,bound⟩ := Representation.mem_tuples.mp (mem_filter.mp hw).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨layer_mem.mpr ⟨?_,?_⟩,?_⟩,?_⟩
    · exact fun i hi => slots_mem.mpr (bound i (List.mem_toFinset.mp hi))
    · rw [List.toFinset_card_of_nodup len.nodup,sz]
    · rwa [sum_of_list len.nodup]
    · rwa [sum_of_list len.nodup]
  · intro w hw u hu eq
    have a := (choice.mp hw).2.1
    have b := (choice.mp hu).2.1
    have p : w.Perm u := (List.perm_ext_iff_of_nodup a.nodup b.nodup).mpr
      (fun i => by rw [← List.mem_toFinset,eq,List.mem_toFinset])
    exact p.eq_of_pairwise (fun _ _ _ _ x y => (lt_asymm x y).elim) a b
  intro s hs
  obtain ⟨v,sq⟩ := mem_filter.mp hs
  obtain ⟨f,lt⟩ := mem_filter.mp v
  obtain ⟨sub,sz⟩ := layer_mem.mp f
  let w := s.sort (· ≥ ·)
  have ws : w.toFinset = s := sort_toFinset _ _
  have pw : w.Pairwise (· > ·) := (sortedGT_sort _).pairwise
  have e : MultipleQuestion.value w = value s := by rw [← sum_of_list pw.nodup,ws]
  refine ⟨w,choice.mpr ⟨?_,pw,?_,by rwa [e],by rwa [e]⟩,ws⟩
  · rw [show w = s.sort (· ≥ ·) from rfl,length_sort,sz]
  intro i hi
  rw [← List.mem_toFinset,ws] at hi
  exact (slots_mem.mp (sub hi)).1

lemma size_bounds (hp : 0 < h) (low : 2^h ≤ m) (d : ℕ) :
    (h-d)^d ≤ d.factorial*(viable h d m).card ∧
    d.factorial*(viable h d m).card ≤ h^d := by
  constructor
  · have sub : layer (h-1) d ⊆ viable h d m := by
      intro s hs
      obtain ⟨inc,len⟩ := layer_mem.mp hs
      have small := small_value inc
      rw [Nat.sub_add_cancel hp] at small
      exact mem_filter.mpr ⟨layer_mem.mpr ⟨inc.trans (slots_mono (by omega)),len⟩,
        small.trans_le low⟩
    have l := Nat.pow_sub_le_descFactorial (h-1) d
    rw [Nat.sub_add_cancel hp,Nat.descFactorial_eq_factorial_mul_choose,← layer_card] at l
    exact l.trans (Nat.mul_le_mul_left _ (card_le_card sub))
  have u := Nat.descFactorial_le_pow h d
  rw [Nat.descFactorial_eq_factorial_mul_choose,← layer_card] at u
  exact (Nat.mul_le_mul_left _ (card_filter_le _ _)).trans u

#print axioms exact
#print axioms size_bounds
end
end JointCounts
