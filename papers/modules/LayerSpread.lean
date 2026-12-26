import LayerCells

/-! Atypical low weights are paid for once per scale. The margin is
one extra selected and one extra free position per block, in expectation. -/
namespace BinaryLayer
open Finset SwapCounts
open scoped Classical
noncomputable section
variable {a b d H k r : ℕ} {s : Finset ℕ}

def interior (a b H k : ℕ) :=
  (b+1)*H ≤ a*k ∧ (b+1)*H + a*k ≤ a*H
def atypical (a b r H k : ℕ) :=
  (layer H k).filter fun s => ¬ regular (a*r) (b*r) s

lemma deviation (inside : interior a b H k) (bad : ¬ regular (a*r) (b*r) s) :
    (r*H:ℝ)^2 ≤ (dev (slots H) (slots (a*r)) k s)^2 := by
  let i := (bottom (a*r) s).card
  have dis : i < b*r ∨ a*r < i+b*r := not_and_or.mp bad |>.imp lt_of_not_ge lt_of_not_ge
  have lo : (b+1:ℝ)*H ≤ a*k := by exact_mod_cast inside.1
  have hi : (b+1:ℝ)*H + a*k ≤ a*H := by exact_mod_cast inside.2
  rw [dev,slots_card,slots_card,Nat.cast_mul]
  change (r*H:ℝ)^2 ≤ ((H:ℝ)*i-k*((a:ℝ)*r))^2
  rcases dis with left|right
  · have low : (i:ℝ) ≤ b*r := by exact_mod_cast left.le
    have h : (r*H:ℝ) ≤ -((H:ℝ)*i-k*((a:ℝ)*r)) := by
      linarith only [mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg (α:=ℝ) r),
        mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) H)]
    simpa only [neg_sq] using pow_le_pow_left₀ (by positivity) h 2
  have high : (a*r:ℝ) ≤ i+b*r := by exact_mod_cast right.le
  exact pow_le_pow_left₀ (by positivity) (by
    linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) r),
      mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α:=ℝ) H)]) 2

theorem rare (inside : interior a b H k) (kh : k ≤ H) (le : a*r ≤ H) (rp : 0 < r)
    (hp : 0 < H) : r*(atypical a b r H k).card ≤ a*H.choose k := by
  let z := dev (slots H) (slots (a*r)) k
  have upper := small_variance
    (show k+(H-k)=(slots H).card by rw [slots_card];omega) (slots_mono le)
  rw [slots_card,slots_card,card_powersetCard,slots_card] at upper
  have rise : (∑ _ ∈ atypical a b r H k, (r*H:ℝ)^2) ≤
      ∑ s ∈ layer H k, (z s)^2 :=
    (sum_le_sum (s:=atypical a b r H k) (fun _ h =>
      deviation inside (mem_filter.mp h).2)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _))
  rw [sum_const,nsmul_eq_mul] at rise
  have h : (atypical a b r H k).card * (r*H)^2 ≤ H.choose k * (a*r*(H-k)*H) := by
    exact_mod_cast rise.trans upper
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r*H^2 by positivity)
  calc
    _ = (atypical a b r H k).card * (r*H)^2 := by ring
    _ ≤ _ := h
    _ ≤ H.choose k * (a*r*H*H) := by gcongr;omega
    _ = _ := by ring

#print axioms rare
end
end BinaryLayer
