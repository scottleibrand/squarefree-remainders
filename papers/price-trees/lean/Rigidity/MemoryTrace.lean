import Rigidity.MemoryDecay

/-! A sorted trace evaluates the true finite pressure and gives
a separate exponentially small remainder for each vertex. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

def memoryCount (L : SplitRows k) (A : SplitSet k) (i : Slot k) : ℕ :=
  (A ∩ pressDesc L i).card

def memoryFold (L : SplitRows k) (p : Prices k) (c : Prices k) (s : List (Slot k)) :=
  s.foldl (fun r j => exchUpdate L p j r) c

structure MemoryTrace (L : SplitRows k) (p : Prices k) (τ : Equiv.Perm (Slot k))
    (A : SplitSet k) (c : Prices k) : Prop where
  nonneg : 0 ≤ c
  decay : ∀ i, c i ≤ 29/100 * p i * (2/5)^memoryCount L A i
  order : ∃ s : List (Slot k), (∀ i, i ∈ s ↔ i ∈ A) ∧ s.Pairwise (fun i j => τ i < τ j) ∧
    memoryFold L p 0 s = c

theorem memoryCount_insert (hv : v ∉ A) (h : splitAncestor L i v) :
    memoryCount L (insert v A) i = memoryCount L A i + 1 := by
  have he : insert v A ∩ pressDesc L i = insert v (A ∩ pressDesc L i) := by
    ext j
    by_cases g : j = v
    · subst j; simp [pressDesc_iff,h]
    simp [g]
  rw [memoryCount,he,card_insert_of_notMem (by simp [hv])]
  rfl

theorem memoryCount_eq (h : ¬ splitAncestor L i v) :
    memoryCount L (insert v A) i = memoryCount L A i := by
  unfold memoryCount
  congr 1
  ext j
  by_cases g : j = v
  · subst j; simp [pressDesc_iff,h]
  simp [g]

theorem MemoryTrace.step (hc : MemoryTrace L p τ A c) (hp : memoryCone L p)
    (ho : lowerOrder L τ) (hs : ∀ i ∈ A, τ i < τ v) :
    MemoryTrace L p τ (insert v A) (exchUpdate L p v c) := by
  have hv : v ∉ A := fun h => (lt_irrefl _ (hs v h))
  refine ⟨exchNext_nonneg (hp.1 _) (exchL_le hp.lower) hc.nonneg,?_,?_⟩
  · intro i
    by_cases h : splitAncestor L i v
    · rw [memoryCount_insert hv h,pow_succ]
      exact (memory_update hp hc.nonneg h).trans
        ((mul_le_mul_of_nonneg_left (hc.decay i) (by norm_num : (0:ℝ) ≤ 2/5)).trans_eq
          (by ring))
    rw [memoryCount_eq h]
    have he := mt exchAnc_mem.mp h
    simp only [exchUpdate,exchRun,exchNext,he,↓reduceIte]
    split
    next e =>
      subst i
      have hz : A ∩ pressDesc L v = ∅ := by
        ext j
        simp only [mem_inter,pressDesc_iff,notMem_empty,iff_false]
        exact fun h => (hs j h.1).not_ge (ho _ _ h.2).le
      rw [memoryCount,hz,card_empty,pow_zero,mul_one]
      exact memory_G_init (hp.1 _) (hp.exchL _).1
    exact hc.decay i
  obtain ⟨s,hm,hw,he⟩ := hc.order
  refine ⟨s ++ [v],?_,?_,?_⟩
  · intro i; simp [hm,or_comm]
  · rw [List.pairwise_append]
    exact ⟨hw,by simp,fun i hi j hj => by
      obtain rfl := List.mem_singleton.mp hj
      exact hs i ((hm _).mp hi)⟩
  simp [memoryFold,List.foldl_append,← he]

theorem memory_trace_stage (hk : 2 ≤ k) (hc : canonicalRows L) (hp : memoryCone L p)
    (ha : lowerIdeal L A) (ho : ∀ i j, p i < p j → τ i < τ j) (ht : exchPrefix τ T) :
    ∃ c, MemoryTrace L p τ (A ∩ T) c ∧ exchState L p τ A T c := by
  have anc := hp.lower.ord ho
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|hne
    · refine ⟨0,⟨le_rfl,fun i => ?_,⟨[],by simp,by simp,rfl⟩⟩,
        .zero lowerOrderMax_proof hk hc hp.lower ha ho⟩
      change (0:ℝ) ≤ _
      have := hp.1 i
      positivity
    obtain ⟨v,hv,hmax⟩ := T.exists_max_image τ hne
    obtain ⟨ht',hv'⟩ := ht.erase hv hmax
    obtain ⟨c,hc',he⟩ := ih _ (erase_ssubset hv) ht'
    have h := exchState.sweep (C:=fun _ => c) he exchOneStep_proof hk hc hp.lower ha anc ht'
      (notMem_erase _ _) hv'
    rw [insert_erase hv,exchSweep] at h
    by_cases hi : v ∈ A
    · rw [ite_eq_left hi] at h
      refine ⟨_,?_,h⟩
      have hs : ∀ i ∈ A ∩ T.erase v, τ i < τ v := by
        intro i hh
        have hh' := mem_erase.mp (mem_inter.mp hh).2
        exact lt_of_le_of_ne (hmax i hh'.2) (τ.injective.ne hh'.1)
      have he' : A ∩ T = insert v (A ∩ T.erase v) := by
        ext j
        by_cases g : j = v
        · subst j; simp [hi,hv]
        simp [g]
      rw [he']
      exact hc'.step hp anc hs
    rw [ite_eq_right hi] at h
    have he' : A ∩ T = A ∩ T.erase v := by
      ext j
      by_cases g : j = v
      · subst j; simp [hi]
      simp [g]
    rw [he']
    exact ⟨_,hc',h⟩

theorem memory_trace (hk : 2 ≤ k) (hc : canonicalRows L) (hp : memoryCone L p)
    (ha : lowerIdeal L A) (ho : ∀ i j, p i < p j → τ i < τ j) :
    ∃ c, MemoryTrace L p τ A c ∧
      lowerSurplus L A p = (∑ i ∈ A, (exchBase L p i - p i)) - ∑ i, c i := by
  obtain ⟨c,hc',he⟩ := memory_trace_stage hk hc hp ha ho
    (T:=univ) (fun _ _ _ _ => mem_univ _)
  rw [inter_univ] at hc'
  refine ⟨c,hc',?_⟩
  rw [lowerSurplus,he.last,sum_sub_distrib]
  ring

end
end Rigidity
