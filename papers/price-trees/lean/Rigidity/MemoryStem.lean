import Rigidity.MemoryLocal

/-! The error is a signed sum of changes in losses at the first
omitting vertex and its ancestors. The sum of their prices is at
most 5/3 times the price of the omitting vertex. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

def memoryStem (L : SplitRows k) (u : Slot k) := insert u (exchAnc L u)

theorem memoryStem_mem : i ∈ memoryStem L u ↔ i = u ∨ splitAncestor L i u := by
  rw [memoryStem,mem_insert,exchAnc_mem]

theorem memory_anc_sum (hp : memoryCone L p) (u : Slot k) {x : ℝ}
    (S : SplitSet k) (hs : S ⊆ exchAnc L u) (hx : 0 ≤ x) (hm : ∀ j ∈ S, p j ≤ x) :
    ∑ j ∈ S, p j ≤ 5/3*x := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · rw [sum_empty]; positivity
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image id hne
  have h : ∀ i ∈ S.erase j, p i ≤ 2/5*p j := by
    intro i hi
    obtain ⟨he,hi⟩ := mem_erase.mp hi
    have e := exchAnc_chain.2 i (hs hi) j (hs hj) (lt_of_le_of_ne (hmax _ hi) he)
    linarith [hp.2 i j e]
  have ih := memory_anc_sum hp u (S.erase j) ((erase_subset ..).trans hs)
    (mul_nonneg (by norm_num) (hp.1 j).le) h
  rw [←add_sum_erase S p hj]
  linarith only [ih,hm _ hj]
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hj

theorem memoryCone.stem (hp : memoryCone L p) (u : Slot k) :
    ∑ i ∈ memoryStem L u, p i ≤ 5/3*p u := by
  have h := memory_anc_sum hp u (exchAnc L u) Subset.rfl
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2/5) (hp.1 u).le)
    (fun j hj => by linarith [hp.2 _ _ (exchAnc_mem.mp hj)])
  rw [memoryStem,sum_insert exchAnc_irrefl]
  linarith

theorem memory_stem_count (hi : i ∈ memoryStem L u) :
    (A ∩ memoryTree L u).card ≤ memoryCount L A i + 1 := by
  have h : A ∩ memoryTree L u ⊆ insert i (A ∩ pressDesc L i) := by
    intro j hj
    obtain ⟨hm,hj⟩ := mem_inter.mp hj
    have he : j ∈ memoryTree L i := by
      have hu : u ∈ memoryTree L i := memoryTree_mem.mpr
        ((memoryStem_mem.mp hi).imp Eq.symm id)
      rcases memoryTree_mem.mp hj with rfl|hj
      · exact hu
      exact memoryTree_down _ hu _ hj
    rcases memoryTree_mem.mp he with rfl|he
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_inter.mpr ⟨hm,(pressDesc_iff _ _ _).mpr he⟩)
  exact (card_le_card h).trans (card_insert_le ..)

def memoryE (n : ℕ) : ℝ := (2/5)^n

theorem memoryE_pos (n : ℕ) : 0 < memoryE n := by unfold memoryE; positivity

theorem MemoryTrace.stem_bound (hc : MemoryTrace L p τ A c)
    (hd : MemoryTrace L p τ (insert w A) d) (hp : memoryCone L p)
    (hw : splitAncestor L u w) (hw' : w ∉ A) (hn : n ≤ (A ∩ memoryTree L u).card)
    (hi : i ∈ memoryStem L u) :
    -(29/100)*p i*memoryE n ≤ c i-d i ∧ c i-d i ≤ 29/40*p i*memoryE n := by
  have hai : splitAncestor L i w :=
    (memoryStem_mem.mp hi).elim (fun e => e.symm ▸ hw) (fun h => (h.trans_child hw).1)
  have h : (2/5:ℝ)^(memoryCount L A i + 1) ≤ memoryE n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hn.trans (memory_stem_count hi))
  have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0:ℝ) ≤ 29/100) (hp.1 i).le)
  have h₁ := hd.decay i
  rw [memoryCount_insert hw' hai] at h₁
  have h₂ : c i ≤ 29/40*p i*memoryE n := by
    apply (hc.decay _).trans
    rw [pow_succ] at h'
    linarith only [h']
  have hc' : 0 ≤ c i := hc.nonneg i
  have hd' : 0 ≤ d i := hd.nonneg i
  constructor <;> linarith only [h',h₁,h₂,hc',hd']

end
end Rigidity
