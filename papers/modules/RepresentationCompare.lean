import RepresentationCost
import RepresentationRepeat

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! Compare a complete finite sieve with ordered distinct representations. -/

def total (L k : ℕ) (f : List ℕ → Prop) := ∑ w ∈ tuples L k, flag (f w)

lemma total_low (L k : ℕ) (f : List ℕ → Prop) : 0 ≤ total L k f :=
  sum_nonneg fun _ _ => nn _

lemma total_high (L k : ℕ) (f : List ℕ → Prop) : total L k f ≤ (L:ℝ)^k := by
  exact (sum_le_sum (s:=tuples L k) (fun w _ => flag_le_one (f w))).trans_eq
    (by rw [sum_size,tuples_size])

theorem total_gap (le : L ≤ a) (k : ℕ) (f : List ℕ → Prop) :
    total L k f ≤ total a k f ∧ total a k f ≤ total L k f + ((a:ℝ)^k-(L:ℝ)^k) := by
  have sub := tuples_mono le k
  constructor
  · exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => nn _)
  have c := sum_le_sum_of_subset_of_nonneg (f:=fun w => 1-flag (f w)) sub
    (fun _ _ _ => sub_nonneg.mpr (flag_le_one _))
  rw [sum_sub_distrib,sum_sub_distrib,sum_size,sum_size,tuples_size,tuples_size] at c
  unfold total
  linarith

theorem below (B L k n : ℕ) : total L k (represents n) ≤ total L k (safe B n) := by
  apply sum_le_sum
  intro w _
  by_cases h : represents n w
  · rw [yes h,yes (safe_of_rep h B)]
  rw [no h]
  exact nn _

lemma at_head {i : ℕ} (B : ℕ) (odd : Odd n) (win : Window m L n)
    (hw : w ∈ tuples L m) (hi : i ∈ range L) :
    flag (safe B n ((1+i)::w)) ≤ flag (represents n ((1+i)::w)) +
      flag (¬((1+i)::w).Nodup) + flag (struck B (n-shift w) i) := by
  have a := nn (represents n ((1+i)::w))
  have b := nn (¬((1+i)::w).Nodup)
  have c := nn (struck B (n-shift w) i)
  by_cases ok : safe B n ((1+i)::w)
  · rw [yes ok]
    by_cases dist : ((1+i)::w).Nodup
    · by_cases valid : represents n ((1+i)::w)
      · rw [yes valid];linarith
      rw [yes (row_fail odd win hw hi ok dist valid)]
      linarith
    rw [yes dist]
    linarith
  rw [no ok]
  linarith

lemma compare (B : ℕ) (odd : Odd n) (win : Window m L n) :
    total L (m+1) (safe B n) ≤
      total L (m+1) (represents n) + repeats L (m+1) + lostRows B L m n := by
  unfold total repeats lostRows hitsAbove
  rw [tuples_sum,tuples_sum,tuples_sum, sum_comm (s:=tuples L m) (t:=range L),
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum (fun _ hw => at_head B odd win hw hi)

end
end Representation
