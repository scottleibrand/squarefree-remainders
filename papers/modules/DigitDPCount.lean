import DigitDPStatement
import LayerDigits

/-! All counts split on the largest available digit. This lemma has no
assumptions about the predicate on the represented integer. -/
namespace DigitDP
open Finset BinaryLayer
open scoped Classical
noncomputable section

def count (h k : ℕ) (P : ℕ → Prop) :=
  ((layer h k).filter (fun s => P (value s))).card

lemma zero (h : ℕ) (P : ℕ → Prop) : count h 0 P = if P 0 then 1 else 0 := by
  rw [count,layer,powersetCard_zero,filter_singleton]
  by_cases t : P (value ∅)
  · rw [ite_eq_left t,card_singleton,ite_eq_left (by simpa [value] using t : P 0)]
  rw [ite_eq_right t,card_empty,ite_eq_right (by simpa [value] using t : ¬P 0)]

lemma none (k : ℕ) (P : ℕ → Prop) :
    count 0 k P = if k = 0 ∧ P 0 then 1 else 0 := by
  cases k with
  | zero => simp [zero]
  | succ k =>
    have empty : layer 0 (k+1) = ∅ := by
      rw [← card_eq_zero,layer_card,Nat.choose_eq_zero_of_lt (by omega)]
    simp [count,empty]

lemma step (h k : ℕ) (P : ℕ → Prop) :
    count (h+1) (k+1) P = count h (k+1) P + count h k (fun z => P (2^(h+1)+z)) := by
  let F := (layer (h+1) (k+1)).filter fun s => P (value s)
  have a : F.filter (fun s => h+1 ∉ s) = (layer h (k+1)).filter (fun s => P (value s)) := by
    ext s
    rw [mem_filter,mem_filter,mem_filter,layer_mem,layer_mem]
    refine ⟨fun ⟨⟨⟨u,v⟩,w⟩,out⟩ => ⟨⟨lower_slots u out,v⟩,w⟩,?_⟩
    rintro ⟨⟨u,v⟩,w⟩
    exact ⟨⟨⟨u.trans (slots_mono (by omega)),v⟩,w⟩,fun x => by
      have := (slots_mem.mp (u x)).2;omega⟩
  have b : (F.filter (fun s => h+1 ∈ s)).card = count h k (fun z => P (2^(h+1)+z)) := by
    unfold count
    symm
    apply card_bij (fun s _ => insert (h+1) s)
    · intro s hs
      obtain ⟨m,p⟩ := mem_filter.mp hs
      obtain ⟨sub,len⟩ := layer_mem.mp m
      have out : h+1 ∉ s := fun x => by have := (slots_mem.mp (sub x)).2;omega
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨layer_mem.mpr
        ⟨insert_subset (slots_mem.mpr ⟨by omega,le_rfl⟩) (sub.trans (slots_mono (by omega))),
          by rw [card_insert_of_notMem out,len]⟩,?_⟩,mem_insert_self ..⟩
      rw [value,sum_insert out]
      exact p
    · intro s hs u hu eq
      have out (t) (m : t ∈ layer h k) : h+1 ∉ t :=
        fun x => by have := (slots_mem.mp ((layer_mem.mp m).1 x)).2;omega
      have e := congrArg (fun t : Finset ℕ => t.erase (h+1)) eq
      simpa only [erase_insert (out s (mem_filter.mp hs).1),
        erase_insert (out u (mem_filter.mp hu).1)] using e
    intro s hs
    obtain ⟨m,mem⟩ := mem_filter.mp hs
    obtain ⟨xs,p⟩ := mem_filter.mp m
    obtain ⟨sub,len⟩ := layer_mem.mp xs
    refine ⟨s.erase (h+1),mem_filter.mpr ⟨layer_mem.mpr
      ⟨lower_slots ((erase_subset ..).trans sub) (by simp),?_⟩,?_⟩,insert_erase mem⟩
    · rw [card_erase_of_mem mem,len,Nat.add_sub_cancel]
    · change P (2^(h+1)+value (s.erase (h+1)))
      rw [value,add_sum_erase s (fun i => (2:ℕ)^i) mem]
      exact p
  have z := card_filter_add_card_filter_not (s:=F) (fun s => h+1 ∈ s)
  rw [a,b,add_comm] at z
  exact z.symm

#print axioms step
end
end DigitDP
