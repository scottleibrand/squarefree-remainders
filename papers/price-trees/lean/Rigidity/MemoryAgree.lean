import Rigidity.MemoryStem

/-! The insertion may be interleaved with arbitrary exterior events.
Only the branch from the first omitting vertex towards the insertion
must retain all its earlier events. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

def memoryAgree (L : SplitRows k) (u w : Slot k) (A B : SplitSet k) : Prop :=
  ∀ i, splitAncestor L u i → i ∈ memoryStem L w →
    ∀ j ∈ memoryTree L i, j ∈ A ↔ j ∈ B

theorem memoryAgree.insert (h : memoryAgree L u w A B) :
    memoryAgree L u w (insert w A) (insert w B) := by
  intro i hi hw j hj
  rw [mem_insert,mem_insert,h _ hi hw _ hj]

theorem memoryAgree.symm (h : memoryAgree L u w A B) : memoryAgree L u w B A :=
  fun _ hi hw _ hj => (h _ hi hw _ hj).symm

theorem memory_parent (hp : ∀ i ∈ memoryTree L u, p i = q i)
    (hv : splitAncestor L u v) : exchL L p v = exchL L q v := by
  refine sum_congr rfl fun i _ => ?_
  by_cases h : directSplit L i v
  · obtain h'|h' := lowerOrder_predecessor h hv
    · rw [hp i (memoryTree_mem.mpr (Or.inl h'.symm))]
    rw [hp i (memoryTree_mem.mpr (Or.inr h'))]
  simp [h]

theorem memory_stem_deeper (hw : splitAncestor L u w)
    (hi : i ∈ memoryStem L w) (he : i ∉ memoryStem L u) : splitAncestor L u i := by
  rcases memoryStem_mem.mp hi with rfl|hi
  · exact hw
  rcases lt_trichotomy i u with h|rfl|h
  · exact False.elim (he (memoryStem_mem.mpr (Or.inr
      (exchAnc_chain.2 _ (exchAnc_mem.mpr hi) _ (exchAnc_mem.mpr hw) h))))
  · exact False.elim (he (mem_insert_self ..))
  exact exchAnc_chain.2 _ (exchAnc_mem.mpr hw) _ (exchAnc_mem.mpr hi) h

variable {a b : Prices k}

theorem MemoryTrace.agree (ha : MemoryTrace L p τ A a) (hb : MemoryTrace L q σ B b)
    (hw : splitAncestor L u w) (hi : i ∈ memoryStem L w) (he : i ∉ memoryStem L u)
    (hp : ∀ i ∈ memoryTree L u, p i = q i)
    (ho : ∀ i ∈ memoryTree L u, ∀ j ∈ memoryTree L u, τ i < τ j → σ i < σ j)
    (hg : memoryAgree L u w A B) : a i = b i := by
  have h := memory_stem_deeper hw hi he
  have g (j) (hj : j ∈ memoryTree L i) : splitAncestor L u j :=
    (memoryTree_mem.mp hj).elim (fun e => e.symm ▸ h) (fun e => (h.trans_child e).1)
  have hs : memoryTree L i ⊆ memoryTree L u :=
    fun j hj => memoryTree_mem.mpr (Or.inr (g j hj))
  exact ha.congr hb memoryTree_down (hg _ h hi)
    (fun j hj => hp _ (hs hj)) (fun j hj => memory_parent hp (g j hj))
    (fun j hj z hz => ho _ (hs hj) _ (hs hz)) _ (mem_insert_self ..)

theorem MemoryTrace.diff (ha : MemoryTrace L p τ A a) (hb : MemoryTrace L q σ B b)
    (hc : MemoryTrace L p τ (insert w A) c) (hd : MemoryTrace L q σ (insert w B) d)
    (hw : splitAncestor L u w) (hA : w ∉ A) (hB : w ∉ B)
    (hp : memoryCone L p) (hq : memoryCone L q)
    (he : ∀ i ∈ memoryTree L u, p i = q i)
    (ho : ∀ i ∈ memoryTree L u, ∀ j ∈ memoryTree L u, τ i < τ j → σ i < σ j)
    (hg : memoryAgree L u w A B)
    (hn : n ≤ (A ∩ memoryTree L u).card) (hn' : n ≤ (B ∩ memoryTree L u).card) :
    (∑ i, a i) - (∑ i, c i) - ((∑ i, b i) - ∑ i, d i) ≤
      17/10 * memoryE n * p u := by
  rw [←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib]
  have ht : 0 < memoryE n := memoryE_pos n
  have hm := hq.stem u
  rw [←he u (mem_insert_self ..)] at hm
  have hl : 0 < p u := hp.1 _
  rw [←sum_subset (subset_univ (memoryStem L u)) (fun i _ hi => show
    a i-c i-(b i-d i) = 0 by
      by_cases h : i ∈ memoryStem L w
      · rw [ha.agree hb hw h hi he ho hg,hc.agree hd hw h hi he ho hg.insert,sub_self]
      simp only [memoryStem,mem_insert,not_or] at h
      rw [ha.off hc h.2 h.1,hb.off hd h.2 h.1,sub_self,sub_self,sub_self])]
  calc
    _ ≤ ∑ i ∈ memoryStem L u, (29/40 * p i * memoryE n + 29/100 * q i * memoryE n) := by
      exact sum_le_sum fun i hi => by
        linarith only [(ha.stem_bound hc hp hw hA hn hi).2,
          (hb.stem_bound hd hq hw hB hn' hi).1]
    _ ≤ _ := by
      rw [sum_add_distrib,←sum_mul,←sum_mul,←mul_sum,←mul_sum]
      linarith only [mul_le_mul_of_nonneg_right (hp.stem u) ht.le,
        mul_le_mul_of_nonneg_right hm ht.le,mul_pos hl ht]

end
end Rigidity
