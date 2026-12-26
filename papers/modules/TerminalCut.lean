import TerminalGroups

/-! Every completion group is a consecutive block in the order of
the sums. A cutoff crosses at most one block, for any group depth. -/
namespace Terminal
open Finset BinaryLayer TerminalStatement
open scoped Classical
noncomputable section
variable {h k j n a : ℕ} {s t u : Finset ℕ}

lemma coarse (a : ℕ) (inc : s ⊆ slots h) :
    2^(a+1) ∣ value (upper a s) := by
  apply dvd_sum
  intro i hi
  obtain ⟨m,o⟩ := mem_sdiff.mp hi
  have le : a+1 ≤ i := by
    have l := (slots_mem.mp (inc m)).1
    rw [slots_mem] at o
    omega
  exact pow_dvd_pow _ le

lemma interval (xs : s ∈ layer h k) (xu : u ∈ layer h k)
    (bt : belongs h s t) (lo : value t ≤ value u) (hi : value u ≤ value s) : u = s := by
  let a := run h s
  obtain ⟨inc,len⟩ := layer_mem.mp xs
  obtain ⟨sub,sz⟩ := layer_mem.mp xu
  have f : value (upper a s) ≤ value u := by
    rw [show upper a s = upper a t from part_eq bt]
    exact le_trans (Nat.le_add_right _ (value (bottom a t))) ((digits a t).le.trans lo)
  have d := digits a s
  have v := digits a u
  have z := small_value (show bottom a s ⊆ slots a from inter_subset_left)
  have w := small_value (show bottom a u ⊆ slots a from inter_subset_left)
  have eq : value (upper a s) = value (upper a u) := by
    obtain ⟨b,p⟩ := coarse a inc
    obtain ⟨c,q⟩ := coarse a sub
    rcases lt_trichotomy b c with l|e|l
    · have m := Nat.mul_le_mul_left (2^(a+1)) l
      rw [Nat.mul_succ] at m
      omega
    · exact p.trans (by rw [q,e])
    have m := Nat.mul_le_mul_left (2^(a+1)) l
    rw [Nat.mul_succ] at m
    omega
  have same := bits_inj (sdiff_subset.trans inc) (sdiff_subset.trans sub) eq
  apply eq_of_subset_of_card_le _ (by omega)
  intro i hi
  by_cases l : i ∈ slots a
  · exact filled h s l
  have m : i ∈ upper a u := mem_sdiff.mpr ⟨hi,l⟩
  rw [upper,← same] at m
  exact (mem_sdiff.mp m).1

def crosses (h k n : ℕ) (s : Finset ℕ) :=
  n ≤ value s ∧ ∃ t ∈ viable h k n, belongs h s t

theorem one_split (h k j n : ℕ) :
    ((layer h (k+j)).filter (crosses h k n)).card ≤ 1 := by
  apply card_le_one.mpr
  intro s hs u hu
  obtain ⟨xs,ls,t,xt,bt⟩ := mem_filter.mp hs
  obtain ⟨xu,lu,v,xv,bv⟩ := mem_filter.mp hu
  rcases le_total (value s) (value u) with le|le
  · exact interval xu xs bv ((mem_filter.mp xv).2.le.trans ls) le
  exact (interval xs xu bt ((mem_filter.mp xt).2.le.trans lu) le).symm

#print axioms one_split
end
end Terminal
