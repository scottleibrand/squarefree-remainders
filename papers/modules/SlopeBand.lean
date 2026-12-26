import SlopeLocal

/-! Complete each selection by inserting its first missing digit.
For a given completed set, the permissible erasures form one interval. -/
namespace Slope
open Finset BinaryLayer Spread EdgeLaw Terminal TerminalStatement
open scoped Classical
noncomputable section
variable {h k K n q W : ℕ} {s : Finset ℕ} {a δ : ℝ}

def start (h n : ℕ) (s : Finset ℕ) :=
  Nat.findGreatest (fun i => 2^i ≤ value s - n) (run h s)

def width (h n : ℕ) (s : Finset ℕ) := run h s - start h n s

lemma start_le (h n : ℕ) (s : Finset ℕ) : start h n s ≤ run h s :=
  Nat.findGreatest_le _

lemma width_le (h n : ℕ) (s : Finset ℕ) : width h n s ≤ h :=
  (Nat.sub_le ..).trans (run_le ..)

lemma span {i : ℕ} (ip : 0 < i) (ir : i ≤ run h s) :
    start h n s < i ↔ value s - n < 2^i := by
  constructor
  · exact fun lt => lt_of_not_ge (Nat.findGreatest_is_greatest
      (P:=fun j => 2^j ≤ value s - n) lt ir)
  intro hi
  by_contra! bad
  have bound : 2^(start h n s) ≤ value s - n :=
    Nat.findGreatest_of_ne_zero (P:=fun j => 2^j ≤ value s - n)
      (n:=run h s) rfl (by omega)
  exact hi.not_ge ((Nat.pow_le_pow_right (by decide) bad).trans bound)

lemma window {i : ℕ} (hi : i ∈ Ioc 0 (width h n s)) :
    start h n s + i ∈ slots (run h s) ∧
    2^(start h n s + i) ≤ value s ∧ value s - n < 2^(start h n s + i) := by
  obtain ⟨p,b⟩ := mem_Ioc.mp hi
  unfold width at b
  have u : start h n s + i ∈ slots (run h s) := slots_mem.mpr ⟨by omega,by omega⟩
  refine ⟨u,?_,(span (slots_mem.mp u).1 (slots_mem.mp u).2).mp (by omega)⟩
  exact single_le_sum (f:=fun j : ℕ => (2:ℕ)^j) (fun _ _ => Nat.zero_le _) (filled h s u)

lemma room (xs : s ∈ layer h (k+1)) (n : ℕ) :
    size (part h (viable h k n) s) ≤ (width h n s:ℝ) := by
  rw [group_size xs,size,Nat.cast_le]
  have sub : EdgeLaw.choices h 1 n s ⊆ (Ioc (start h n s) (run h s)).image (fun i => {i}) := by
    intro t ht
    have m : t ∈ layer (run h s) 1 ∧ (value s < n ∨ value s-n < value t) := by
      unfold EdgeLaw.choices at ht
      split at ht
      · exact ⟨ht,Or.inl (by assumption)⟩
      exact ⟨(mem_filter.mp ht).1,Or.inr (mem_filter.mp ht).2⟩
    obtain ⟨inc,len⟩ := layer_mem.mp m.1
    obtain ⟨i,rfl⟩ := card_eq_one.mp len
    obtain ⟨p,b⟩ := slots_mem.mp (inc (mem_singleton_self i))
    refine mem_image.mpr ⟨i,mem_Ioc.mpr ⟨(span p b).mpr ?_,b⟩,rfl⟩
    rcases m.2 with low|low
    · rw [Nat.sub_eq_zero_of_le low.le]; positivity
    simpa [value] using low
  exact (card_le_card sub).trans (card_image_le.trans_eq (Nat.card_Ioc ..))

#print axioms span
#print axioms window
#print axioms room
end
end Slope
