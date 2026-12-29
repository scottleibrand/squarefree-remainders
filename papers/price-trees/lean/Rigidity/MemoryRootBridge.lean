import Rigidity.MemoryRootFree

/-! Conditional entropy at the root of an arbitrary subtree. -/
namespace Rigidity
open Finset Real
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

variable {μ : BitColumn k → ℝ}

theorem memory_root_integrate (hk : 2 ≤ k) (hc : canonicalRows L)
    (ho : lowerOrder L τ) (h : exchSubStage L A B u)
    (hg : ∀ i ∈ B, ∀ j ∈ A, τ i < τ j → j ∈ B) (hu : ∀ i ∈ B, τ u ≤ τ i)
    (hs : B ⊆ memoryTree L u) (he : A \ B.erase u = memoryStem L u)
    (hx : ∀ i ∉ memoryStem L u, c i = 0) (hn : 0 ≤ c)
    (hp : sharpPath L p c u) (hμ : μ ∈ probVectors (BitColumn k)) :
    exchSubValue L p τ A (B.erase u) c μ + log 3*p u ≤
      ((∑ i ∈ memoryStem L u, exchBase L p i) - ∑ i, c i) + lowerPress L B p := by
  have h₁ := memory_root_fresh hk hc ho h hg hu p hμ
  have h₂ := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left
    (memory_root_potential hc h hs he hx hn hp x) (hμ.1 x))
  simp only [mul_add,sum_add_distrib,mul_left_comm (μ _) (p u),
    ←sum_mul,←mul_sum,hμ.2,one_mul] at h₂
  rw [exchSubValue]
  linarith only [h₁,h₂]

theorem memory_root_relative (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : lowerCone L p) (h : exchSubStage L A B u)
    (hs : B ⊆ memoryTree L u) (he : A \ B.erase u = memoryStem L u) :
    lowerPress L A p + log 3*p u ≤ lowerPress L (memoryStem L u) p + lowerPress L B p := by
  obtain ⟨τ,hτ⟩ := hp.sorted
  have ho := hp.ord hτ
  let T := lowerPrefix τ ((τ u).val+1)
  have ht (i) : i ∈ T ↔ τ i ≤ τ u := lowerPrefix_mem.trans Nat.lt_succ_iff
  have hS : memoryStem L u ⊆ T := by
    intro i hi
    exact (ht i).mpr ((memoryStem_mem.mp hi).elim
      (fun e => (congrArg _ e).le) (fun e => (ho _ _ e).le))
  have hb (j) (hj : j ∈ B.erase u) : τ u < τ j :=
    ho _ _ (memory_stem_overlap hs hj)
  have hST (i) (hi : i ∈ T) : i ∈ memoryStem L u ↔ i ∈ A := by
    rw [←he,mem_sdiff]
    exact and_iff_left (fun e => (hb _ e).not_ge ((ht _).mp hi))
  have hg (i) (hi : i ∈ B) (j) (hj : j ∈ A) (e : τ i < τ j) : j ∈ B := by
    by_contra h'
    have h₁ : j ∈ memoryStem L u := he ▸
      (mem_sdiff.mpr ⟨hj,fun g => h' (mem_of_mem_erase g)⟩ : j ∈ A \ B.erase u)
    have h₂ : τ u ≤ τ i := (memoryTree_mem.mp (hs hi)).elim
      (fun e => (congrArg τ e.symm).le) (fun e => (ho _ _ e).le)
    exact (h₂.trans_lt e).not_ge ((ht _).mp (hS h₁))
  have hu (i) (hi : i ∈ B) : τ u ≤ τ i := (memoryTree_mem.mp (hs hi)).elim
    (fun e => (congrArg τ e.symm).le) (fun e => (ho _ _ e).le)
  have hT : A \ T = B.erase u := by
    ext i
    rw [mem_sdiff]
    constructor
    · intro e
      by_contra h'
      exact e.2 (hS (by rw [←he]; exact mem_sdiff.mpr ⟨e.1,h'⟩))
    exact fun e => ⟨h.sub (mem_of_mem_erase e),fun hi => (hb _ e).not_ge ((ht _).mp hi)⟩
  obtain ⟨c,hc'⟩ := SharpTrack.exists L p τ (memoryStem L u) (τ u).isLt
  have ha₁ := hc'.state hk hc ho hp.1 h.ideal (fun _ _ => rfl) hST
  obtain ⟨μ,hμ,hμ'⟩ := ha₁.witness hτ
  rw [show lowerPrefix τ ((τ u).val+1) = T from rfl,hT] at hμ'
  have hm : ∀ i j, splitAncestor L i j → p i ≤ p j :=
    fun i j h => by linarith [hp.1 i,hp.2 _ _ h]
  have hl := memory_stem_ideal L u
  have h₁ := memory_root_integrate hk hc ho h hg hu hs he
    (fun _ => hc'.active hl) (hc'.nonneg hp.1 hm)
    (hc'.path hp.1 hm hl ho (mem_insert_self ..) (hS (mem_insert_self ..))) hμ
  have h₂ := (hc'.state hk hc ho hp.1 hl
    (fun _ _ => rfl) (fun _ _ => Iff.rfl)).upper _ hμ
  rw [show lowerPrefix τ ((τ u).val+1) = T from rfl,sdiff_eq_empty_iff_subset.mpr hS] at h₂
  simp only [exchSubValue,exchPot_last,←sum_mul,hμ.2,one_mul,
    exchEval_restrict,sum_empty,zero_add] at h₂
  linarith only [h₁,h₂,hμ']

end
end Rigidity
