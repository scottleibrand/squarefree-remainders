import Rigidity.LowerOrderValue
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

theorem lowerSurplus_low (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : lowerCone L p) (ha : lowerIdeal L A) (hv : v ∉ A)
    (hb : lowerIdeal L (insert v A)) (hd : directSplit L w v)
    (he : p v = 7/5 * p w) : lowerSurplus L (insert v A) p ≤ lowerSurplus L A p := by
  obtain ⟨π,hπ⟩ := hp.sorted
  obtain ⟨q,hq,_,heq,hl⟩ := lowerOrderMax_proof hk hc hp hb hπ
  have hw : w ∈ A := (mem_insert.mp (hb _ _ hd.1 (mem_insert_self ..))).resolve_left hd.1.1.ne
  have hlast := ha.bottom hv
  obtain ⟨_,hh,hz⟩ := bottom_score (hb.full hk) hlast (mem_insert_self ..) hq
    (hl _ Subset.rfl hb _ (mem_insert_self ..))
  have hr : (insert v A).erase v = A := erase_insert hv
  have h₁ := erase_gain hc (hb.full hk) hlast hd (mem_insert_self ..) hq.1
    (hl _ Subset.rfl hb w (mem_insert_of_mem hw))
    (by rw [hr]; exact hl _ (subset_insert ..) ha w hw)
  rw [hr] at h₁
  have h₂ : retainedScore L π q (insert v A) w + 7/5*(retainedScore L π q (insert v A) v-1)
      ≤ retainedScore L π q A w := by
    linarith [mul_le_mul_of_nonneg_left hz
      (show 0 ≤ Real.log 2 / 2 by linarith [Real.log_two_gt_d9]),Real.log_three_lt_d9,Real.log_two_gt_d9]
  let d := p v * (retainedScore L π q (insert v A) v-1)
  have hm (j) (_ : j ∈ univ) :
      p j * lowerGradient L π q (insert v A) j + (if j = w then d else 0) ≤
      p j * lowerGradient L π q A j + (if j = v then d else 0) := by
    by_cases hj : j = w
    · subst j
      simp [lowerGradient,hw,hd.1.1.ne,d,he]
      linarith [mul_le_mul_of_nonneg_left h₂ (hp.1 w).le]
    by_cases hj' : j = v
    · subst j; simp [lowerGradient,hv,hj,d]
    by_cases hmem : j ∈ A
    · have hs := score_erase_le (τ:=π) hq.1 (L:=L) (A:=insert v A) (mem_insert_of_mem hmem) hj'
      rw [hr] at hs
      simp [lowerGradient,hmem,hj,hj']
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hs _) (hp.1 j).le
    simp [lowerGradient,hmem,hj,hj']
  have h := sum_le_sum hm
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,add_le_add_iff_right] at h
  apply le_trans _ (lowerGradient_le (π:=π) hq)
  rw [lowerSurplus,heq,←lowerGradient_value]
  exact h

theorem lowerSurplus_empty (L : SplitRows k) (p : Prices k) : lowerSurplus L ∅ p = 0 := by
  obtain ⟨π,q,hq,h⟩ := lowerPress_max L ∅ p
  simp [lowerSurplus,h,priceEval,retainedScore]

theorem lowerSurplus_first (hk : 2 ≤ k) (hc : canonicalRows L) (hp : lowerCone L p)
    (ha : lowerIdeal L {v}) (he : p v = 1) :
    lowerSurplus L {v} p ≤ 1 := by
  obtain ⟨π,hπ⟩ := hp.sorted
  obtain ⟨q,hq,_,h,hl⟩ := lowerOrderMax_proof hk hc hp ha hπ
  have hb : splitBottom L v {v} := by
    intro j hj h
    obtain rfl := mem_singleton.mp hj
    exact lt_irrefl _ h.1.1
  have hh := (bottom_score (ha.full hk) hb (mem_singleton_self _) hq
    (hl _ Subset.rfl ha _ (mem_singleton_self _))).2.1
  rw [lowerSurplus,h,←lowerGradient_value,priceEval,sum_eq_single v]
  · simp [lowerGradient,he]
    linarith [Real.log_three_lt_d9]
  · intro j _ hj; simp [lowerGradient,hj]
  simp


end
end Rigidity
