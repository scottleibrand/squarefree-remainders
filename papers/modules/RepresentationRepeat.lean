import RepresentationTuples

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! Limiting the number of tuples with repeated exponents costs at
most k²/L in relative terms. This estimate includes all overlaps. -/

def repeats (L k : ℕ) := ∑ w ∈ tuples L k, flag (¬ w.Nodup)

lemma copies (L : ℕ) (w : List ℕ) :
    ∑ i ∈ range L, flag (1+i ∈ w) ≤ (w.length:ℝ) := by
  rw [flag_sum,size,Nat.cast_le]
  let U := (range L).filter (fun i => 1+i ∈ w)
  have sub : U.image (fun i => 1+i) ⊆ w.toFinset := by
    intro a h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact List.mem_toFinset.mpr (mem_filter.mp hi).2
  have e := card_le_card sub
  rw [card_image_of_injOn (show Set.InjOn (fun i : ℕ => 1+i) U from
    fun _ _ _ _ eq => Nat.add_left_cancel eq)] at e
  exact e.trans (List.toFinset_card_le _)

lemma again (i : ℕ) (w : List ℕ) :
    flag (¬ ((1+i)::w).Nodup) ≤ flag (¬ w.Nodup) + flag (1+i ∈ w) := by
  by_cases h : w.Nodup
  · simp [h]
  have t : ¬((1+i)::w).Nodup := fun z => h (List.nodup_cons.mp z).2
  rw [yes h,yes t]
  exact le_add_of_nonneg_right (nn _)

lemma repeat_step (L k : ℕ) :
    repeats L (k+1) ≤ (L:ℝ)*repeats L k + (L:ℝ)^k * k := by
  rw [repeats,tuples_sum,sum_comm]
  have bd (w : List ℕ) (h : w ∈ tuples L k) :
      ∑ i ∈ range L, flag (¬ ((1+i)::w).Nodup) ≤
        (L:ℝ)*flag (¬w.Nodup) + (k:ℝ) := by
    refine le_trans (sum_le_sum (fun i _ => again i w)) ?_
    rw [sum_add_distrib,sum_scale,size,card_range]
    exact add_le_add le_rfl ((copies L w).trans_eq (by rw [(mem_tuples.mp h).1]))
  apply (sum_le_sum bd).trans_eq
  rw [sum_add_distrib,← mul_sum,sum_scale,tuples_size,repeats]

theorem repeat_cost (L k : ℕ) :
    (L:ℝ)*repeats L k ≤ (k:ℝ)^2 * (L:ℝ)^k := by
  induction k with
  | zero => simp [repeats,tuples]
  | succ k ih =>
    refine (mul_le_mul_of_nonneg_left (repeat_step L k) (Nat.cast_nonneg L)).trans ?_
    rw [pow_succ (L:ℝ) k,Nat.cast_succ]
    have b : (k:ℝ)^2 + k ≤ ((k:ℝ)+1)^2 := by nlinarith
    have a := mul_le_mul_of_nonneg_right b (show 0 ≤ (L:ℝ)^k by positivity)
    have c : (L:ℝ)*repeats L k + (L:ℝ)^k*k ≤ ((k:ℝ)+1)^2 * (L:ℝ)^k := by linarith
    linarith only [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg L)]

end
end Representation
