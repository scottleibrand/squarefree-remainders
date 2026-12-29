import Rigidity.SharpFlowCases
import Rigidity.SharpTied
namespace Rigidity
open Real Finset SharpBeta
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {p : Prices k} {τ : Equiv.Perm (Slot k)}
  {v w u i j : Slot k}


def sharpParent (L : SplitRows k) (w : Slot k) : Slot k :=
  if h : ∃ v, directSplit L v w then h.choose else w

theorem sharpParent_eq (hd : directSplit L v w) : sharpParent L w = v := by
  have h : ∃ v, directSplit L v w := ⟨_,hd⟩
  rw [sharpParent,dite_eq_left h]
  exact h.choose_spec.unique hd

def sharpFlat (L : SplitRows k) (p : Prices k) (A : SplitSet k) : Prices k :=
  fun w => if w ∈ A then p (sharpParent L w) else p w

def sharpTerm (L : SplitRows k) (p : Prices k) (w : Slot k) :=
  p (sharpParent L w) * sharpSaving (sharpRewardBound L w) (p w / p (sharpParent L w))

theorem SharpRanges.total (H : SharpRanges L τ p) (hk : 4 ≤ k)
    (hc : canonicalRows L) (S : SharpSeries L τ p) :
    1 + ∑ v, sharpAdjusted L p v ≤ sharpUniform * ∑ w ∈ bottomSet L, sharpTerm L p w := by
  apply le_trans (sharpPay_total hk hc S H.lo)
  rw [mul_sum]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨v,hd⟩ := bottom_parent (by omega) hw
  have h := (div_le_iff₀ (H.pos v)).mp (H.classify hk hc S hd hw).saving
  rw [sharpTerm,sharpParent_eq hd]
  refine h.trans_eq ?_
  ring

theorem SharpRanges.monotone (H : SharpRanges L τ p) (S : SharpSeries L τ p)
    (ha : splitAncestor L i j) : 2 * p i ≤ p j := by
  obtain ⟨w,hd⟩ := lowerOrder_parent (Nat.zero_lt_of_lt ha.1) L
  have h := (le_div_iff₀ (H.pos w)).mp (ratio_lower.trans (H.lo w j hd))
  rcases lowerOrder_predecessor hd ha with rfl|hh
  · exact h
  linarith [S.cone.2 _ _ hh,H.pos i]

variable {A B : SplitSet k}

theorem sharpFlat_keep (ha : A ⊆ bottomSet L) (h : splitAncestor L v w) :
    sharpFlat L p A v = p v := ite_eq_right (fun e => ancestor_not_bottom h (ha e))

theorem SharpRanges.flat (H : SharpRanges L τ p) (S : SharpSeries L τ p)
    (ha : A ⊆ bottomSet L) :
    tiedMonotone L (sharpFlat L p A) ∧ tiedEdge L (sharpFlat L p A) := by
  refine ⟨⟨fun i => ?_,fun i j hij => ?_⟩,fun i j hij hne => ?_⟩
  · unfold sharpFlat
    split <;> exact H.pos _
  · rw [sharpFlat_keep ha hij]
    by_cases hj : j ∈ A
    · obtain ⟨w,hd⟩ := lowerOrder_parent (Nat.zero_lt_of_lt hij.1) L
      rw [sharpFlat,ite_eq_left hj,sharpParent_eq hd]
      rcases lowerOrder_predecessor hd hij with rfl|hh
      · exact le_rfl
      linarith [H.monotone S hh,H.pos i]
    rw [sharpFlat,ite_eq_right hj]
    linarith [H.monotone S hij,H.pos i]
  obtain ⟨v,hv⟩ := hne
  rw [sharpFlat_keep ha hij,sharpFlat_keep ha ((pressDesc_iff ..).mp hv)]
  exact H.monotone S hij

end
end Rigidity
