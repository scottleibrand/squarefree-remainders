import Rigidity.SharpFlowBudget
namespace Rigidity
open Real Finset SharpBeta
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {p : Prices k} {τ : Equiv.Perm (Slot k)}
  {v w u i j : Slot k}


theorem sharpPay_total (hk : 4 ≤ k) (hc : canonicalRows L)
    (H : SharpSeries L τ p) (hr : ∀ i j, directSplit L i j → ratio ≤ p j / p i) :
    1 + ∑ v, sharpAdjusted L p v ≤
      ∑ w ∈ bottomSet L, (sharpAdjusted L p w + sharpIn L τ p w) := by
  let z : Slot k := ⟨0,by omega⟩
  have hz : z ∉ bottomSet L := by
    have ha : splitAncestor L z (⟨1,by omega⟩ : Slot k) :=
      ⟨show 0 < (1:ℕ) by decide, fun t ht => (Nat.not_lt_zero _ ht).elim⟩
    exact ancestor_not_bottom ha
  have loc (v : Slot k) :
      (if v = z then (1:ℝ) else 0) + sharpAdjusted L p v + sharpIn L τ p v ≤
      (∑ w, sharpPay L τ p v w) +
      (if v ∈ bottomSet L then sharpAdjusted L p v + sharpIn L τ p v else 0) := by
    by_cases hv : v ∈ bottomSet L
    · have hne : v ≠ z := fun h => hz (h ▸ hv)
      rw [ite_eq_left hv,ite_eq_right hne,zero_add]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sharpPay_pos H.cone.1 _ _)
    have hmove : ¬ ∃ w u, sharpMove L v w u := by
      rintro ⟨_,_,h⟩
      exact hv (mem_bottomSet.mpr h.1)
    rw [ite_eq_right hv,add_zero,sharpAdjusted_retain p hmove]
    simp only [show v = z ↔ v.val = 0 from Fin.ext_iff]
    linarith [sharpPay_covers (τ:=τ) H.cone.1 hv,sharpIn_le H (by omega) hc hr v]
  have h := sum_le_sum (s := univ) (fun v _ => loc v)
  have he : ∑ v, ∑ w, sharpPay L τ p v w = ∑ w, sharpIn L τ p w := by
    rw [sum_comm]
    rfl
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,he] at h
  rw [← sum_filter,show univ.filter (fun v => v ∈ bottomSet L) = bottomSet L by ext; simp] at h
  linarith

end
end Rigidity
