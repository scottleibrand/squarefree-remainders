import Rigidity.MemoryMatch

/-! Finite-memory pressure, marginal-error lemma. The local argument
uses the actual weighted conditional entropy supremum with the
common price order restored after deleting the exterior. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

theorem memory_truncate (hk : 2 ≤ k) (hc : canonicalRows L) (hp : memoryCone L p)
    (hw : splitAncestor L u w) (hA : memoryReady L u w A n) (hB : memoryReady L u w B n)
    (hg : memoryAgree L u w A B) :
    |memoryMarginal L p A w - memoryMarginal L p (B ∩ memoryTree L u) w| ≤
      17/10 * memoryE n * p u := by
  obtain ⟨τ,ht⟩ := hp.lower.sorted
  obtain ⟨σ,hs⟩ := memory_sort τ (memoryTree L u)
  let f (t : ℝ) := |memoryMarginal L p A w -
    memoryMarginal L (memoryScale p (memoryTree L u) t) B w|
  have hf : Continuous f :=
    (continuous_const.sub (memoryMarginal_continuous _ _ _ _ _)).abs
  have hz : f 0 ≤ 17/10 * memoryE n * p u := by
    apply le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
      (s:=Set.Ioi (0:ℝ)) (hf.tendsto 0))
    filter_upwards [hs.eventually hp.1 ht,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
      with t he ht' hl
    exact memory_match hk hc hp (hp.scale memoryTree_down ht' hl.le) hw hA hB hg
      (fun i hi => (ite_eq_left hi).symm) ht he hs.inside
  have he : insert w B ∩ memoryTree L u = insert w (B ∩ memoryTree L u) := by
    ext j
    by_cases h : j = w
    · subst j; simp [memoryTree_mem,hw]
    simp [h]
  unfold f memoryMarginal at hz
  rw [memory_scale_zero hp.1,he,memory_scale_zero hp.1] at hz
  exact hz

def memoryIdeal (L : SplitRows k) (u : Slot k) (B : SplitSet k) :=
  ∀ j ∈ B, ∀ i ∈ memoryTree L u, splitAncestor L i j → i ∈ B

theorem memoryIdeal.enlarge (hb : memoryIdeal L u B) (hs : B ⊆ memoryTree L u) :
    lowerIdeal L (B ∪ exchAnc L u) := by
  intro i j e hj
  rw [mem_union] at hj ⊢
  rcases hj with hj|hj
  · rcases memoryTree_mem.mp (hs hj) with rfl|h
    · exact Or.inr (exchAnc_mem.mpr e)
    rcases lt_trichotomy i u with h'|rfl|h'
    · exact Or.inr (exchAnc_mem.mpr
        (exchAnc_chain.2 _ (exchAnc_mem.mpr e) _ (exchAnc_mem.mpr h) h'))
    · exact Or.inl (hb _ hj _ (mem_insert_self ..) e)
    exact Or.inl (hb _ hj _ (memoryTree_mem.mpr (Or.inr
      (exchAnc_chain.2 _ (exchAnc_mem.mpr h) _ (exchAnc_mem.mpr e) h'))) e)
  exact Or.inr (exchAnc_chain.1 _ _ e hj)

theorem memory_tree_not_anc (hi : i ∈ memoryTree L u) : i ∉ exchAnc L u := by
  rcases memoryTree_mem.mp hi with rfl|hi
  · exact exchAnc_irrefl
  exact fun h => hi.1.not_ge (exchAnc_mem.mp h).1.le

/-- A is the real prefix and B is the local prefix in a list rooted at u.
It suffices that B retains all earlier entries from w's branch, even if
the truncation in the opposite branch is chosen adversarially. -/
theorem memory_marginal_error (hk : 2 ≤ k) (hc : canonicalRows L) (hp : memoryCone L p)
    (hw : splitAncestor L u w) (hA : lowerIdeal L A) (hA' : lowerIdeal L (insert w A))
    (hw' : w ∉ A) (hs : B ⊆ A ∩ memoryTree L u) (hB : memoryIdeal L u (insert w B))
    (hg : memoryAgree L u w A B) (hn : n ≤ B.card) :
    |memoryMarginal L p A w - memoryMarginal L p B w| ≤ 17/10 * memoryE n * p u := by
  have hwt : w ∈ memoryTree L u := memoryTree_mem.mpr (Or.inr hw)
  have hs' : B ⊆ memoryTree L u := hs.trans inter_subset_right
  have hb : memoryIdeal L u B := by
    intro j hj i hi e
    refine (mem_insert.mp (hB _ (mem_insert_of_mem hj) _ hi e)).resolve_left ?_
    rintro rfl
    exact hw' (hA _ _ e (mem_inter.mp (hs hj)).1)
  have he : (B ∪ exchAnc L u) ∩ memoryTree L u = B := by
    ext i
    rw [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_right (memory_tree_not_anc h.2),
      fun hi => ⟨Or.inl hi,hs' hi⟩⟩
  have h₁ : memoryReady L u w A n :=
    ⟨hw',hA,hA',hn.trans (card_le_card hs)⟩
  have h₂ : memoryReady L u w (B ∪ exchAnc L u) n := by
    refine ⟨fun h => hw' (mem_inter.mp (hs ((mem_union.mp h).resolve_right
      (memory_tree_not_anc hwt)))).1,hb.enlarge hs',?_,by rwa [he]⟩
    rw [←insert_union]
    exact hB.enlarge (insert_subset hwt hs')
  have h₃ : memoryAgree L u w A (B ∪ exchAnc L u) := by
    intro i hi hw'' j hj
    have hji : i ∈ memoryTree L u := memoryTree_mem.mpr (Or.inr hi)
    have hju : j ∈ memoryTree L u := by
      rcases memoryTree_mem.mp hj with rfl|hj
      · exact hji
      exact memoryTree_down _ hji _ hj
    rw [hg i hi hw'' j hj,mem_union,or_iff_left (memory_tree_not_anc hju)]
  simpa only [he] using memory_truncate hk hc hp hw h₁ h₂ h₃

end
end Rigidity
