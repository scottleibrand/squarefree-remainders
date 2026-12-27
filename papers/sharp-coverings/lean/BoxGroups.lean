import BoxTwo
namespace Protected
open Finset
open scoped Classical
noncomputable section
variable {F : Finset ℕ} {a : ℕ → ℕ} {x K : ℕ}

def missing (F : Finset ℕ) (a : ℕ → ℕ) (x K : ℕ) (M : Finset Mark) :=
  (range K).filter fun i => ¬∃ d ∈ groupAt F a x i, efficient M i d

lemma parts :
    (rest F a x K).card + (∑ i ∈ range K, (groupAt F a x i).card) = F.card := by
  have dis : Set.PairwiseDisjoint (↑(range K) : Set ℕ) (groupAt F a x) :=
    fun _ _ _ _ ne => group_disjoint F a x ne
  have sub : (range K).biUnion (groupAt F a x) ⊆ F := by
    intro d hd
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hd
    exact (mem_filter.mp h).1
  rw [←card_biUnion dis,rest,card_sdiff_add_card_eq_card sub]

/-- A non-singleton branch pays for its own missing binary level.
All odd constraints are charged to the same leftover rows. -/
theorem efficient_branches (h : common F a K) (pos : ∀ d ∈ F, 0 < d)
    (sx : Miss F id a x) :
    ∃ M : Finset Mark, K + M.card + (missing F a x K M).card ≤ F.card := by
  have sub : rest F a x K ⊆ F := sdiff_subset
  obtain ⟨M,e,c⟩ := explain_one (F:=rest F a x K) (d:=id)
    (fun i h => pos i (sub h)) (fun i h => sx i (sub h))
  obtain ⟨n,hn⟩ := (insert K F).exists_nat_subset_range
  have size (d) (hd : d ∈ F) := mem_range.mp (hn (mem_insert_of_mem hd))
  have kn := mem_range.mp (hn (mem_insert_self ..))
  have factor (i : ℕ) (hi : i ∈ range K) :
      1 + (if i ∈ missing F a x K M then 1 else 0) ≤ (groupAt F a x i).card := by
    obtain ⟨d,hd,f,hf,g⟩ := two_points h pos size kn e sx (mem_range.mp hi)
    split
    next no =>
      have ne : d ≠ f := fun eq => (mem_filter.mp no).2 ⟨d,hd,g eq⟩
      exact one_lt_card.mpr ⟨d,hd,f,hf,ne⟩
    next =>
      exact card_pos.mpr ⟨d,hd⟩
  have tot := sum_le_sum factor
  have eq : (range K).filter (· ∈ missing F a x K M) = missing F a x K M := by
    ext i
    exact mem_filter.trans ⟨And.right,fun hi => ⟨(mem_filter.mp hi).1,hi⟩⟩
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,sum_boole,eq,Nat.cast_id] at tot
  have t := parts (F:=F) (a:=a) (x:=x) (K:=K)
  exact ⟨M,by omega⟩

#print axioms efficient_branches
end
end Protected
