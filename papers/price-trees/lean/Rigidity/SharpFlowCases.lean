import Rigidity.SharpFlowRanges
namespace Rigidity
open Real Finset SharpBeta
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {p : Prices k} {τ : Equiv.Perm (Slot k)}
  {v w u i j : Slot k}


theorem sharp_mark_branch (h : directSplit L v w) (hb : ¬sharpSole L v w) :
    sharpRewardBound L w = log 2 := by
  have hn : ¬ ∃ i, sharpSole L i w := by
    rintro ⟨i,hi⟩
    have he := h.unique hi.1
    subst i
    exact hb hi
  simp [sharpRewardBound,hn]

theorem SharpRanges.classify (H : SharpRanges L τ p) (hk : 4 ≤ k)
    (hc : canonicalRows L) (S : SharpSeries L τ p) (hd : directSplit L v w)
    (hb : w ∈ bottomSet L) :
    SharpCharge (sharpRewardBound L w) (p w/p v) (sharpTerminal L τ p w / p v) := by
  have hv := H.pos v
  rw [sharpTerminal,sharpIn_direct hd,add_div]
  by_cases hs : sharpSole L v w
  · have hr : v.val ≠ 0 := by
      intro he
      obtain ⟨i,hi,hn⟩ := sharp_root_child hk he hd hb
      exact hn (hs.2 i hi)
    obtain ⟨u,hu⟩ := lowerOrder_parent (Nat.pos_of_ne_zero hr) L
    have he : ¬ sharpBonus L τ v w := fun h => hr h.1
    rw [ite_eq_right he,add_zero,sharpShare,ite_eq_left hs,one_mul]
    by_cases ha : sharpSole L u v
    · have hm : sharpMove L w v u := ⟨mem_bottomSet.mp hb,hs,ha⟩
      have hg : ∃ v u, sharpMove L w v u := ⟨_,_,hm⟩
      refine SharpCharge.move (by simp [sharpRewardBound,hg]) (H.strong hu hd) ?_
      rw [sharpAdjusted_move p hm]
      exact add_le_add (H.movecost hu) ((div_le_iff₀ hv).mpr (sharpIn_cap H.pos H.lo v))
    have hg : ¬ ∃ v u, sharpMove L w v u := by
      rintro ⟨i,j,h⟩
      obtain rfl := h.2.1.1.unique hd
      obtain rfl := h.2.2.1.unique hu
      exact ha h.2.2
    refine SharpCharge.only (by simp [sharpRewardBound,hg,show ∃ i, sharpSole L i w from ⟨_,hs⟩])
      (H.strong hu hd) ?_
    rw [sharpAdjusted_retain p hg,sharpInput_direct hu,add_div,div_self hv.ne',
      sharpShare,ite_eq_right ha,mul_div_assoc]
    linarith [H.credit hu hd]
  have hg : ¬ ∃ v u, sharpMove L w v u := by
    rintro ⟨i,j,h⟩
    have he := hd.unique h.2.1.1
    subst i
    exact hs h.2.1
  rw [sharpAdjusted_retain p hg,sharpShare,ite_eq_right hs]
  by_cases he : sharpBonus L τ v w
  · rw [ite_eq_left he,sharpInput_root he.1,add_zero]
    obtain ⟨i,hi,hi',ht⟩ := (he.2.resolve_left hs).resolve_left (not_not.mpr hb)
    refine SharpCharge.second (sharp_mark_branch hd hs) (H.later hd hi' he.1 hb hi ht).le ?_
    have h : 1/p v ≤ log 3-1 := (div_le_iff₀ hv).mpr (S.root_credit (by omega) hc he.1)
    rw [add_div,mul_div_assoc,div_self hv.ne']
    linarith
  refine SharpCharge.branch (sharp_mark_branch hd hs) (H.lo v w hd) ?_
  rw [ite_eq_right he,add_zero,mul_div_assoc,add_div,div_self hv.ne']
  linarith [H.charge hd]

end
end Rigidity
