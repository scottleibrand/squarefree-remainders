import WeightStatement
import LayerConclusion

/-! Count binary words by removing a zero or a one at the right end.
An admissible test can only accept even words ending in 10. -/
namespace WeightCounts
open Finset WeightStatement
open scoped Classical
noncomputable section
variable {L k t : ℕ} {P : ℕ → Prop}

def tally (P : ℕ → Prop) (L k : ℕ) := (words L k).filter P
def odds (P : ℕ → Prop) (L k : ℕ) := (tally P L k).filter Odd

lemma low (x : ℕ) (ht : t ≤ 1) : weight (2*x+t) = weight x+t := by
  by_cases h : t = 0 ∧ x = 0
  · simp [h.1,h.2]
  rw [add_comm,weight,weight,Nat.digits_add 2 (by decide) t x (by omega) (by omega),
    List.sum_cons,add_comm]

lemma mem {x} : x ∈ tally P L k ↔ x < 2^L ∧ weight x = k ∧ P x := by
  simp only [tally,words,mem_filter,mem_range,and_assoc]

lemma double (P : ℕ → Prop) (L k : ℕ) :
    ((tally P (L+1) k).filter fun x => ¬Odd x).card =
      (tally (fun x => P (2*x)) L k).card := by
  symm
  apply card_bij (fun x _ => 2*x)
  · intro x hx
    obtain ⟨lt,e,p⟩ := mem.mp hx
    have w := low x (show 0 ≤ 1 by decide)
    simp only [Nat.add_zero] at w
    simp only [mem_filter,mem,Nat.odd_iff,pow_succ]
    exact ⟨⟨by omega,by omega,p⟩,by omega⟩
  · intro x _ y _ e
    omega
  intro y hy
  obtain ⟨g,no⟩ := mem_filter.mp hy
  obtain ⟨lt,e,p⟩ := mem.mp g
  rw [pow_succ] at lt
  rw [Nat.odd_iff] at no
  have eq : 2*(y/2) = y := by omega
  have w := low (y/2) (show 0 ≤ 1 by decide)
  simp only [eq,Nat.add_zero] at w
  exact ⟨y/2,mem.mpr ⟨by omega,by omega,by rwa [eq]⟩,eq⟩

lemma split_count (P : ℕ → Prop) (L k : ℕ) :
    (tally P (L+1) k).card =
      (odds P (L+1) k).card + (tally (fun x => P (2*x)) L k).card := by
  rw [← double,odds,card_filter_add_card_filter_not]

lemma all_odd (L k : ℕ) : (odds (fun _ => True) (L+1) (k+1)).card = (words L k).card := by
  symm
  apply card_bij (fun x _ => 2*x+1)
  · intro x hx
    obtain ⟨lt,e⟩ := mem_filter.mp hx
    rw [mem_range] at lt
    rw [odds,mem_filter,mem,pow_succ,low x (show 1 ≤ 1 from le_rfl),e,Nat.odd_iff]
    exact ⟨⟨by omega,rfl,trivial⟩,by omega⟩
  · intro x _ y _ e
    omega
  intro y hy
  obtain ⟨g,o⟩ := mem_filter.mp hy
  obtain ⟨lt,e,_⟩ := mem.mp g
  rw [pow_succ] at lt
  rw [Nat.odd_iff] at o
  have eq : 2*(y/2)+1 = y := by omega
  have w := low (y/2) (show 1 ≤ 1 from le_rfl)
  rw [eq] at w
  exact ⟨y/2,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,eq⟩

lemma zero_odd (P : ℕ → Prop) (L : ℕ) : odds P L 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro y h
  obtain ⟨g,o⟩ := mem_filter.mp h
  have e := (mem.mp g).2.1
  rw [Nat.odd_iff] at o
  have w := low (y/2) (show 1 ≤ 1 from le_rfl)
  rw [show 2*(y/2)+1 = y by omega] at w
  omega

lemma all_words (L k : ℕ) : (tally (fun _ => True) L k) = words L k := by
  simp [tally]

theorem words_count (L k : ℕ) : (words L k).card = L.choose k := by
  induction L generalizing k with
  | zero =>
    cases k <;> simp [words,weight,Finset.filter_singleton]
  | succ L ih =>
    rw [← all_words,split_count,all_words,ih]
    cases k with
    | zero => simp [zero_odd]
    | succ k => rw [all_odd,ih,Nat.choose_succ_succ]

theorem paired (good : BinaryLayer.compatible P) (L k : ℕ) :
    (tally P (L+1) k).card = (odds P (L+1) k).card + (odds P L k).card := by
  rw [split_count]
  congr 2
  ext x
  rw [odds,mem_filter,mem,mem]
  by_cases o : Odd x
  · simp [o,good.2 x o]
  have no : ¬P (2*x) := by
    intro h
    rw [Nat.odd_iff] at o
    exact good.1 _ h (by omega)
  simp [o,no]

end
end WeightCounts
