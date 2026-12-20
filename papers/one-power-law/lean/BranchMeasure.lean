import BranchPattern

/-! Elementary signed counting identities. Before stopping, compare two
different sample sizes. At the threshold use only a one-class upper bound. -/
namespace ShiftGap.Branch
open Finset Real
noncomputable section
open scoped Classical

abbrev yes : Test := fun _ => True
def testAt (S : Finset ℕ) (e : ℕ) : Test := fun n => Blocks S n e
def outside (S : Finset ℕ) (e : ℕ) : Test := fun n => ¬Blocks S n e

/-- Both samples use the same convention v for covered patterns. -/
structure Sample (T B L : ℕ) (v : Prop) where
  X : ℕ
  F : Test
  size : (B*T)^2 ≤ X
  force : ∀ n ∈ Ioc 0 X, Odd n → F n → SmallFailures 1 L B n
  agree : ∀ n ∈ Ioc 0 X, Odd n → limited B n → (F n ↔ v)

variable {T B L : ℕ} {v : Prop}
variable (A C : Sample T B L v)

def part (s : Finset ℕ) (a : Assignment) (H : Test) :=
  freq A.X (fun n => matchesAt s a n ∧ A.F n ∧ H n)

def diff (s : Finset ℕ) (a : Assignment) (H : Test) :=
  part A s a H - part C s a H

theorem part_nn (s : Finset ℕ) (a : Assignment) (H : Test) :
    0 ≤ part A s a H := freq_nn ..

theorem split (s : Finset ℕ) (a : Assignment) (H K : Test) :
    part A s a H = part A s a (fun n => H n ∧ K n) +
      part A s a (fun n => H n ∧ ¬K n) := by
  let G (n : ℕ) := matchesAt s a n ∧ A.F n ∧ H n
  have h := card_filter_add_card_filter_not (s:=(Ioc 0 A.X).filter G) K
  unfold part freq count
  rw [← add_div,← Nat.cast_add]
  congr 2
  convert h.symm using 2
  all_goals
    try apply congrArg Finset.card
    ext n
    simp only [mem_filter,G,and_assoc]

theorem diff_empty (s : Finset ℕ) (a : Assignment) (e : ℕ) :
    diff A C s a (testAt ∅ e) = 0 := by
  simp [diff,part,freq,count,testAt,Blocks]

theorem part_insert {s S : Finset ℕ} {q : ℕ} (fresh : q ∉ s) (a : Assignment) (e : ℕ) :
    part A s a (testAt (insert q S) e) =
      part A s a (testAt S e) + part A (insert q s) (Function.update a q e) (outside S e) := by
  rw [split A s a _ (testAt S e)]
  congr 1
  · apply freq_congr
    intro n _
    simp only [testAt,Blocks,exists_mem_insert]
    tauto
  · apply freq_congr
    intro n _
    rw [match_step _ fresh]
    simp only [testAt,outside,Blocks,exists_mem_insert]
    exact ⟨fun h => ⟨⟨h.1,h.2.2.1.resolve_right h.2.2.2⟩,h.2.1,h.2.2.2⟩,
      fun h => ⟨h.1.1,h.2.1,Or.inl h.1.2,h.2.2⟩⟩

theorem diff_insert {s S : Finset ℕ} {q : ℕ} (fresh : q ∉ s) (a : Assignment) (e : ℕ) :
    diff A C s a (testAt (insert q S) e) =
      diff A C s a (testAt S e) + diff A C (insert q s) (Function.update a q e) (outside S e) := by
  unfold diff
  rw [part_insert A fresh,part_insert C fresh]
  ring

theorem part_outside (s S : Finset ℕ) (a : Assignment) (e : ℕ) :
    part A s a (outside S e) = part A s a yes - part A s a (testAt S e) := by
  rw [split A s a yes (testAt S e)]
  simp only [yes,true_and]
  change _ = part A s a (testAt S e) + part A s a (outside S e) - part A s a (testAt S e)
  ring

theorem diff_outside (s S : Finset ℕ) (a : Assignment) (e : ℕ) :
    diff A C s a (outside S e) = diff A C s a yes - diff A C s a (testAt S e) := by
  unfold diff
  rw [part_outside A,part_outside C]
  ring

theorem part_agree {s : Finset ℕ} {a : Assignment} (hs : valid B s) (cov : full s a) :
    part A s a yes = if v then freq A.X (matchesAt s a) else 0 := by
  have h (n : ℕ) (hn : n ∈ Ioc 0 A.X) (hm : matchesAt s a n) : A.F n ↔ v :=
    A.agree n hn hm.1 ⟨s,hs,fun e => (blocks_iff hs hm e).mpr (cov e)⟩
  split_ifs with hv
  · exact freq_congr (fun n hn => ⟨fun l => l.1,fun m => ⟨m,(h n hn m).mpr hv,trivial⟩⟩)
  rw [← freq_false A.X]
  exact freq_congr (fun n hn => ⟨fun l => hv ((h n hn l.1).mp l.2.1),False.elim⟩)

theorem x_pos (hb : 0 < B) (ht : 0 < T) : 0 < A.X :=
  (Nat.pow_pos (Nat.mul_pos hb ht)).trans_le A.size

theorem part_le {s : Finset ℕ} (a : Assignment) (H : Test)
    (hs : valid B s) (le : P s ≤ B*T) : part A s a H ≤ 2/(P s:ℝ)^2 := by
  have hp := pos hs
  have hl := (Nat.pow_le_pow_left le 2).trans A.size
  have hX := (Nat.pow_pos hp).trans_le hl
  apply le_trans (freq_mono (G:=matchesAt s a) (fun _ _ h => h.1))
  by_cases ex : ∃ m, matchesAt s a m
  · obtain ⟨m,hm⟩ := ex
    have small : 1/(A.X:ℝ) ≤ 1/(P s:ℝ)^2 :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hl)
    have upper := (abs_le.mp (freq_class hs hm hX)).2
    rw [show 1/(2*(P s:ℝ)^2) = (1/(P s:ℝ)^2)/2 by ring] at upper
    rw [show 2/(P s:ℝ)^2 = 2*(1/(P s:ℝ)^2) by ring]
    linarith [show 0 ≤ 1/(P s:ℝ)^2 by positivity]
  have eq : freq A.X (matchesAt s a) = freq A.X (fun _ => False) :=
    freq_congr (fun n _ => ⟨fun h => ex ⟨n,h⟩,False.elim⟩)
  rw [eq,freq_false];positivity

theorem diff_late {s : Finset ℕ} (a : Assignment) (H : Test)
    (ht : 0 < T) (hs : valid B s) (lo : T ≤ P s) (hi : P s ≤ B*T) :
    |diff A C s a H| ≤ charge T (P s) := by
  apply le_trans _ (at_limit ht lo)
  rw [diff,abs_le]
  constructor <;> linarith [part_le A a H hs hi,part_le C a H hs hi,part_nn A s a H,part_nn C s a H]

theorem diff_covered {s : Finset ℕ} {a : Assignment}
    (hb : 0 < B) (ht : 0 < T) (hs : valid B s) (co : full s a) (le : P s < T) :
    |diff A C s a yes| ≤ charge T (P s) := by
  rw [diff,part_agree A hs co,part_agree C hs co]
  split_ifs
  · by_cases ex : ∃ m, matchesAt s a m
    · obtain ⟨m,hm⟩ := ex
      have small (Z : Sample T B L v) : 1/(Z.X:ℝ) ≤ 1/(T:ℝ)^2 :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left T hb) 2).trans Z.size)
      have near (Z : Sample T B L v) :
          |freq Z.X (matchesAt s a) - 1/(2*(P s:ℝ)^2)| ≤ 1/(T:ℝ)^2 :=
        (freq_class hs hm (x_pos Z hb ht)).trans (small Z)
      have mono : charge T T ≤ charge T (P s) := by
        have hp := pos hs
        unfold charge w
        gcongr
      apply le_trans _ ((at_limit ht le_rfl).trans mono)
      have h1 := abs_le.mp (near A)
      have h2 := abs_le.mp (near C)
      rw [show 2/(T:ℝ)^2 = 2*(1/(T:ℝ)^2) by ring,abs_le]
      constructor <;> linarith
    have z (N : ℕ) : freq N (matchesAt s a) = 0 :=
      (freq_congr (fun n _ => ⟨fun h => ex ⟨n,h⟩,False.elim⟩)).trans (freq_false N)
    rw [z,z,sub_zero,abs_zero]
    exact charge_nn ..
  rw [sub_zero,abs_zero]
  exact charge_nn ..

end
end ShiftGap.Branch
