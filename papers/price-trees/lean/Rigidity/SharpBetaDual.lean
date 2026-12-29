import Rigidity.SharpBetaDelete

/-! The ancestral superlevel dual, sharp.tex (A). The deletion argument
gives the required chronology without strict submodularity or limits. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}

theorem SharpSeries.upper (h : SharpSeries L τ p) (hk : 2 ≤ k) (hc : canonicalRows L) :
    treeValue (permuteRows L τ.symm) * (∑ v, p v) ≤ 1 := by
  let M := permuteRows L τ.symm
  let q : Prices k := p ∘ τ.symm
  obtain ⟨t,ht,hu⟩ := (h.chronology.cone hc h.cone).normal hk
  let r : Prices k := fun i => t * q i
  have he : r ∘ τ = fun i => t * p i := by ext; simp [r,q]
  have hsum : t * (∑ v, p v) = 1 := by
    have hs : ∑ i, r i = 1 := hu.1.2
    rw [← Equiv.sum_comp τ] at hs
    simpa [r,q,←mul_sum] using hs
  have hb (i : Fin k) : netPressure M i.val r ≤ t := by
    rw [show M = _ from rfl,← h.chronology.net hc i r,he]
    have he : lowerSurplus L (lowerPrefix τ i.val) (fun i => t*p i) =
        t * lowerSurplus L (lowerPrefix τ i.val) p := by
      rw [lowerSurplus,lowerPress_scale (p:=p) ht.le (fun i => rfl),lowerSurplus,mul_sub,mul_sum]
    rw [he,h.stage _ (by omega)]
    split <;> simp [ht.le]
  obtain ⟨_,_,_,w,hw,h₁⟩ := treeValue_attained M hk
  have h₂ : treeValue M ≤ t := by
    apply (h₁ r hu).trans
    apply le_trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i) (hw.1 i)))
    rw [←sum_mul,hw.2,one_mul]
  exact (mul_le_mul_of_nonneg_right h₂ (sum_nonneg (fun i _ => (h.cone.1 i).le))).trans hsum.le

theorem SharpSeries.compare (h : SharpSeries L τ p) (hk : 2 ≤ k) (hc : canonicalRows L) :
    treeEndpoint (permuteRows L τ.symm) ≤ 1/(1 + ∑ v, p v) := by
  have hs := h.upper hk hc
  have hn : 0 ≤ ∑ v, p v := sum_nonneg (fun i _ => (h.cone.1 i).le)
  have ht := treeValue_nonneg (permuteRows L τ.symm) hk
  rw [treeEndpoint,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem sharpSeries_dominates (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : lowerCone L p) (hs : sharpSuper L p) :
    ∃ τ q, SharpSeries L τ q ∧ (∑ v, q v) ≤ ∑ v, p v := by
  obtain ⟨τ,ho,h⟩ := sharpSuper_dual hk hc hp hs
  obtain ⟨q,hq⟩ := sharpSeries_exists hk hc ho
  have hn : 0 < treeValue (permuteRows L τ.symm) := by
    refine lt_of_le_of_ne (treeValue_nonneg _ hk) (fun e => ?_)
    rw [←e,zero_mul] at h
    exact one_pos.not_ge h
  exact ⟨τ,q,hq,(mul_le_mul_iff_right₀ hn).mp ((hq.upper hk hc).trans h)⟩

end
end Rigidity
