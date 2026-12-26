import TerminalStatement
import BufferConclusion

/-! Filling the first j missing positions gives a partition. Two
different completed sets cannot have a common preimage. -/
namespace Terminal
open Finset BinaryLayer TerminalStatement
open scoped Classical
noncomputable section
variable {h k j n a : ℕ} {s t u : Finset ℕ}

lemma run_le (h : ℕ) (s : Finset ℕ) : run h s ≤ h :=
  Nat.findGreatest_le _

lemma filled (h : ℕ) (s : Finset ℕ) : slots (run h s) ⊆ s :=
  Nat.findGreatest_spec (P:=fun a => Ioc 0 a ⊆ s) (Nat.zero_le h) (by simp)

lemma within (le : a ≤ h) (inc : slots a ⊆ s) : a ≤ run h s :=
  Nat.le_findGreatest le inc

def belongs (h : ℕ) (s t : Finset ℕ) := t ⊆ s ∧ s \ t ⊆ slots (run h s)

lemma grow (xs : s ∈ layer h k) (fit : k < h) :
    ∃ a ∈ slots h, a ∉ s ∧ a ≤ run h (insert a s) := by
  obtain ⟨inc,len⟩ := layer_mem.mp xs
  have ex : (slots h \ s).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset inc,slots_card,len];omega
  let a := (slots h \ s).min' ex
  obtain ⟨i,o⟩ := mem_sdiff.mp (min'_mem _ ex)
  refine ⟨a,i,o,within (slots_mem.mp i).2 ?_⟩
  intro b hb
  obtain ⟨bp,le⟩ := slots_mem.mp hb
  rw [mem_insert]
  by_cases hs : b ∈ s
  · exact Or.inr hs
  exact Or.inl (le_antisymm le (min'_le _ _ (mem_sdiff.mpr
    ⟨slots_mem.mpr ⟨bp,le.trans (slots_mem.mp i).2⟩,hs⟩)))

lemma complete (xt : t ∈ layer h k) (fit : k+j ≤ h) :
    ∃ s ∈ layer h (k+j), belongs h s t := by
  induction j with
  | zero =>
    refine ⟨t,xt,Subset.refl _,?_⟩
    simp
  | succ j ih =>
    obtain ⟨s,xs,sub,added⟩ := ih (by omega)
    obtain ⟨a,l,out,loc⟩ := grow xs (by omega)
    obtain ⟨inc,len⟩ := layer_mem.mp xs
    have bigger : s ⊆ insert a s := subset_insert ..
    have more : run h s ≤ run h (insert a s) :=
      within (run_le ..) ((filled ..).trans bigger)
    refine ⟨insert a s,layer_mem.mpr ⟨insert_subset l inc,?_⟩,sub.trans bigger,?_⟩
    · rw [card_insert_of_notMem out,len];omega
    intro b hb
    obtain ⟨m,z⟩ := mem_sdiff.mp hb
    rcases mem_insert.mp m with rfl|x
    · exact slots_mem.mpr ⟨(slots_mem.mp l).1,loc⟩
    exact slots_mono more (added (mem_sdiff.mpr ⟨x,z⟩))

lemma nest (a : belongs h s t) (b : belongs h u t)
    (le : run h s ≤ run h u) : s ⊆ u := by
  intro i hi
  by_cases x : i ∈ t
  · exact b.1 x
  exact filled h u (slots_mono le (a.2 (mem_sdiff.mpr ⟨hi,x⟩)))

lemma unique (x : s ∈ layer h k) (y : u ∈ layer h k)
    (a : belongs h s t) (b : belongs h u t) : s = u := by
  have eq := (layer_mem.mp x).2.trans (layer_mem.mp y).2.symm
  rcases le_total (run h s) (run h u) with l|l
  · exact eq_of_subset_of_card_le (nest a b l) eq.ge
  exact (eq_of_subset_of_card_le (nest b a l) eq.le).symm

lemma part_eq (a : belongs h s t) :
    upper (run h s) s = upper (run h s) t := by
  ext i
  rw [upper,upper,mem_sdiff,mem_sdiff]
  refine ⟨fun ⟨m,o⟩ => ⟨?_,o⟩,fun ⟨m,o⟩ => ⟨a.1 m,o⟩⟩
  exact by_contradiction fun z => o (a.2 (mem_sdiff.mpr ⟨m,z⟩))

#print axioms complete
#print axioms unique
end
end Terminal
