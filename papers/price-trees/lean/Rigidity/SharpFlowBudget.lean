import Rigidity.SharpFlow
namespace Rigidity
open Real Finset SharpBeta
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {p : Prices k} {τ : Equiv.Perm (Slot k)}
  {v w u i j : Slot k}


theorem sharpIn_le (H : SharpSeries L τ p) (hk : 2 ≤ k) (hc : canonicalRows L)
    (hr : ∀ i j, directSplit L i j → ratio ≤ p j / p i) (w : Slot k) :
    sharpIn L τ p w ≤ sharpInput L p w := by
  by_cases hw : w.val = 0
  · rw [sharpIn_root hw,sharpInput_root hw]
  obtain ⟨v,hd⟩ := lowerOrder_parent (Nat.pos_of_ne_zero hw) L
  rw [sharpIn_direct hd,sharpInput_direct hd]
  split
  · rename_i he
    rw [sharpInput_root he.1]
    have h := H.root_credit hk hc he.1
    have hs := (sharpShare_bounds (L:=L) (v:=v) (w:=w)).1
    have hp := (H.cone.1 v).le
    have h₁ := mul_le_mul_of_nonneg_right log_three_lt_d9.le hp
    have h₂ := mul_le_mul_of_nonneg_right sharp_J_lb hp
    nlinarith [mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ sharpShare L v w by linarith),mul_le_mul_of_nonneg_right hs hp]
  rw [add_zero]
  exact mul_le_mul_of_nonneg_left (sharpIn_cap H.cone.1 hr v)
    (by linarith [(sharpShare_bounds (L:=L) (v:=v) (w:=w)).1])

theorem sharpPay_pair (hp : ∀ i, 0 < p i) (hi : directSplit L v i)
    (hj : directSplit L v j) (hne : i ≠ j) :
    p v + sharpInput L p v + (if v.val = 0 then (1:ℝ) else 0) ≤
      sharpPay L τ p v i + sharpPay L τ p v j := by
  have hs := (sharpShare_bounds (L:=L) (v:=v) (w:=i)).1
  have ht := (sharpShare_bounds (L:=L) (v:=v) (w:=j)).1
  have h : 0 ≤ p v + sharpInput L p v := add_nonneg (hp v).le (sharpInput_pos hp _)
  have hb : (if v.val = 0 then (1:ℝ) else 0) ≤
      (if sharpBonus L τ v i then 1 else 0) + (if sharpBonus L τ v j then 1 else 0) := by
    by_cases hv : v.val = 0
    · have hl : sharpBonus L τ v i ∨ sharpBonus L τ v j := by
        by_cases hu : i ∈ bottomSet L
        · by_cases hw : j ∈ bottomSet L
          · rcases lt_or_gt_of_ne (τ.injective.ne hne) with he|he
            · exact Or.inr ⟨hv,Or.inr (Or.inr ⟨i,hu,hi,he⟩)⟩
            exact Or.inl ⟨hv,Or.inr (Or.inr ⟨j,hw,hj,he⟩)⟩
          exact Or.inr ⟨hv,Or.inr (Or.inl hw)⟩
        exact Or.inl ⟨hv,Or.inr (Or.inl hu)⟩
      rcases hl with he|he <;> simp only [hv,he,↓reduceIte] <;> split <;> norm_num
    simp only [hv,↓reduceIte]
    split <;> split <;> norm_num
  simp only [sharpPay,hi,hj,↓reduceIte]
  linarith [mul_le_mul_of_nonneg_right hs h,mul_le_mul_of_nonneg_right ht h]

theorem sharpPay_covers (hp : ∀ i, 0 < p i) (hv : v ∉ bottomSet L) :
    p v + sharpInput L p v + (if v.val = 0 then (1:ℝ) else 0) ≤
      ∑ w, sharpPay L τ p v w := by
  have h := mt mem_bottomSet.mpr hv
  unfold splitBottom at h
  push Not at h
  obtain ⟨i,_,hi⟩ := h
  have hn := sharpPay_pos (L:=L) (τ:=τ) hp v
  by_cases he : sharpSole L v i
  · apply le_trans _ (single_le_sum (f:=sharpPay L τ p v) (fun j _ => hn j) (mem_univ i))
    simp [sharpPay,hi,sharpShare,he,sharpBonus]
  have h' : ¬ ∀ j, directSplit L v j → j = i := fun g => he ⟨hi,g⟩
  push Not at h'
  obtain ⟨j,hj,hne⟩ := h'
  apply le_trans (sharpPay_pair hp hi hj (Ne.symm hne))
  have hh := sum_le_sum_of_subset_of_nonneg (f:=sharpPay L τ p v)
    (subset_univ ({i,j} : Finset _)) (fun j _ _ => hn j)
  simpa [Ne.symm hne] using hh

end
end Rigidity
