import DigitDPCount

namespace DigitDP
open Finset BinaryLayer DigitDPStatement LayerStatement
open scoped Classical
noncomputable section
variable {h k M : ℕ}

lemma mem (P : ℕ → Prop) (s : Finset ℕ) : s ∈ ((layer h k).filter (fun t => P (value t))) ↔
    s ∈ layer h k ∧ P (value s) := mem_filter

lemma agree {P Q : ℕ → Prop} (a : ∀ x < 2^(h+1), P x ↔ Q x) :
    count h k P = count h k Q := by
  rw [count,count]
  congr 1
  ext s
  rw [mem P,mem Q]
  exact and_congr_right fun hs => a _ (small_value (layer_mem.mp hs).1)

theorem tab (P : ZMod M → Prop) (h k : ℕ) (x : ZMod M) :
    table P h k x = count h k (fun z => P (x-z)) := by
  induction h generalizing k x with
  | zero => simp [table,none]
  | succ h ih =>
    cases k with
    | zero => simp [table,zero]
    | succ k =>
      rw [table,step,ih,ih]
      congr 1
      apply agree
      intro z _
      simp [sub_sub]

theorem qry (P : ZMod M → Prop) (h k n : ℕ) :
    query P h k n = count h k (fun z => z < n ∧ P (↑(n-z))) := by
  induction h generalizing k n with
  | zero =>
    rw [query,tab,none,none]
    by_cases p : 0 < n <;> simp [p]
  | succ h ih =>
    cases k with
    | zero =>
      rw [query,tab,zero,zero]
      by_cases p : 0 < n <;> simp [p]
    | succ k =>
      rw [query,step]
      split
      next gt =>
        rw [tab,ih]
        congr 1
        · apply agree
          intro z l
          simp only [l.trans gt,true_and,Nat.cast_sub (l.trans gt).le]
        apply agree
        intro z _
        simp only [Nat.sub_sub,Nat.lt_sub_iff_add_lt,add_comm z (2^(h+1))]
      next le =>
        have empty : count h k (fun z => 2^(h+1)+z < n ∧ P (↑(n-(2^(h+1)+z)))) = 0 := by
          rw [count,card_eq_zero,eq_empty_iff_forall_notMem]
          intro s hs
          rw [mem (fun z => 2^(h+1)+z < n ∧ P (↑(n-(2^(h+1)+z))))] at hs
          exact le ((Nat.le_add_right ..).trans_lt hs.2.1)
        rw [ih,empty,add_zero]

theorem exact : exactness := by
  intro M _ P h k
  constructor
  · intro x
    rw [tab,count]
    congr 1
    ext s
    rw [mem_filter,mem_filter]
    simp [layer,slots,value]
  intro n
  rw [qry,count]
  congr 1
  ext s
  rw [mem (fun z => z < n ∧ P (↑(n-z))),mem_filter,trials,mem_filter]
  exact and_assoc.symm

#print axioms exact
end
end DigitDP
