import Rigidity.MemoryRootChain

/-! Pointwise comparison with a free subtree root. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

variable {x : BitColumn k} {μ : BitColumn k → ℝ}

theorem memory_root_front (hc : canonicalRows L) (h : exchSubStage L A B u)
    (hs : B ⊆ memoryTree L u) (he : A \ B.erase u = memoryStem L u) :
    exchFront L p A (B.erase u) x =
      2*p u*log 2 - exchFreePay L p B u x := by
  rw [exchFront,he,memoryStem,sum_insert exchAnc_irrefl]
  have h' : ∑ i ∈ exchAnc L u, ∑ j ∈ B.erase u, exchLost L p (B.erase u) x i j = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    exact ite_eq_right fun g =>
      g.1.2 ⟨u,exchAnc_mem.mp hi,memory_stem_overlap hs hj⟩
  rw [h',add_zero,←exchLost_step hc h]
  exact sum_congr rfl fun j hj => by rw [exchLost,exchLost,h.merge hj]

theorem memory_root_box (hs : B ⊆ memoryTree L u)
    (hx : ∀ i ∉ memoryStem L u, c i = 0) (hn : 0 ≤ c)
    (hp : sharpPath L p c u) (x : BitColumn k) :
    (∑ i, c i) - (∑ i, exchBox L (B.erase u) c x i) ≤
      p u*pressD 0 - p u*(if exchBoth L B u x then pressD 0 else 0) := by
  by_cases hb : exchBoth L B u x
  · rw [ite_eq_left hb,sub_self]
    refine sub_nonpos.mpr (sum_le_sum fun i _ => ?_)
    by_cases hi : i ∈ memoryStem L u
    · have he : exchBoth L (B.erase u) i x := exchBoth_iff.mpr fun j hj _ =>
        exchBoth_iff.mp hb j (mem_of_mem_erase hj) (memory_stem_overlap hs hj)
      exact (ite_eq_left he).ge
    simp [exchBox,hx _ hi]
  rw [ite_eq_right hb,mul_zero,sub_zero]
  apply (sub_le_self _ (sum_nonneg (fun i _ => ite_nonneg (hn i) le_rfl))).trans
  rw [←sum_subset (subset_univ _) (fun i _ hi => hx i hi),pressD,exp_zero,
    show (2:ℝ)+1=3 by norm_num]
  exact hp.1

theorem memory_root_potential (hc : canonicalRows L) (h : exchSubStage L A B u)
    (hs : B ⊆ memoryTree L u) (he : A \ B.erase u = memoryStem L u)
    (hx : ∀ i ∉ memoryStem L u, c i = 0) (hn : 0 ≤ c)
    (hp : sharpPath L p c u) (x : BitColumn k) :
    exchPot L p A (B.erase u) c x +
        (log 3)*p u ≤
      ((∑ i ∈ memoryStem L u, exchBase L p i) - ∑ i, c i) +
        p u * exchBranchPay L B u (fun _ => 0) x := by
  have hD : pressD 0 = 2*log 2 - log 3 := by
    rw [pressD,exp_zero,show (2:ℝ)+1=3 by norm_num]
  have hh := memory_root_box hs hx hn hp x
  have h₁ : p u*pressD 0 = p u*(2*log 2-log 3) := by rw [hD]
  rw [exchPot,he,memory_root_front hc h hs he,exchFreePay,exchBranchPay]
  linarith only [h₁,hh]

theorem memory_root_fresh (hk : 2 ≤ k) (hc : canonicalRows L)
    (ho : lowerOrder L τ) (h : exchSubStage L A B u)
    (hg : ∀ i ∈ B, ∀ j ∈ A, τ i < τ j → j ∈ B) (hu : ∀ i ∈ B, τ u ≤ τ i)
    (p : Prices k) (hμ : μ ∈ probVectors (BitColumn k)) :
    priceEval p (retainedScore L τ μ (B.erase u)) +
      p u * (∑ x, μ x * exchBranchPay L B u (fun _ => 0) x) ≤ lowerPress L B p := by
  obtain ⟨ν,hν,_,he,hg⟩ := (exchOneStep_proof hk hc ho h.ideal h.sub hg h.mem hu
    (fun _ => 0) (fun _ _ _ => rfl) _ hμ).2
  simp only [ite_self,mul_zero,sum_const_zero,add_zero] at hg
  rw [←hg,←exchEval_step h.mem he]
  exact lowerPress_le hν

end
end Rigidity
