import Rigidity.MemoryAgree

/-! Zero prices outside the retained set give precisely its pressure.
The proof preserves the original supremum over laws and orders. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

def memoryScale (p : Prices k) (D : SplitSet k) (t : ℝ) (j : Slot k) :=
  if j ∈ D then p j else t * p j

structure MemorySort (D : SplitSet k) (τ σ : Equiv.Perm (Slot k)) : Prop where
  first : ∀ i ∉ D, ∀ j ∈ D, σ i < σ j
  inside : ∀ i ∈ D, ∀ j ∈ D, τ i < τ j → σ i < σ j
  outside : ∀ i ∉ D, ∀ j ∉ D, τ i < τ j → σ i < σ j

theorem memory_sort (τ : Equiv.Perm (Slot k)) (D : SplitSet k) :
    ∃ σ, MemorySort D τ σ := by
  let a (i : Slot k) : ℝ := (τ i).val + (if i ∈ D then (k:ℝ) else 0)
  have h (i) : 0 ≤ a i := by unfold a; split <;> positivity
  obtain ⟨C⟩ := pressCuts_exists h
  have ho (i j) (hij : a i < a j) : C.order i < C.order j :=
    lt_of_not_ge (fun e => hij.not_ge (C.ordered _ _ e))
  refine ⟨C.order,fun i hi j hj => ho _ _ ?_,fun i hi j hj e => ho _ _ ?_,
    fun i hi j hj e => ho _ _ ?_⟩
  · simp only [a,hi,hj,↓reduceIte,add_zero]
    exact lt_add_of_nonneg_of_lt (by positivity) (by exact_mod_cast exchSlot (τ i))
  · simp only [a,hi,hj,↓reduceIte,add_lt_add_iff_right]
    exact_mod_cast (show (τ i).val < (τ j).val from e)
  simp only [a,hi,hj,↓reduceIte,add_zero]
  exact_mod_cast (show (τ i).val < (τ j).val from e)

theorem MemorySort.score (hs : MemorySort D τ σ) (hi : i ∈ D)
    (μ : BitColumn k → ℝ) :
    retainedScore L σ μ A i = retainedScore L τ μ (A ∩ D) i := by
  have e : (fun x y => ∀ j ∈ A, σ i < σ j → splitLetter L j x = splitLetter L j y) =
      (fun x y => ∀ j ∈ A ∩ D, τ i < τ j → splitLetter L j x = splitLetter L j y) := by
    funext x y
    apply propext
    constructor
    · exact fun h j hj hh => h _ (mem_inter.mp hj).1 (hs.inside _ hi _ (mem_inter.mp hj).2 hh)
    intro h j hj hh
    have h' : j ∈ D := by_contra fun hj' => hh.not_ge (hs.first _ hj' _ hi).le
    have ht : τ i < τ j := by
      refine lt_of_not_ge fun h'₀ => ?_
      rcases h'₀.eq_or_lt with e|e
      · exact hh.ne (congrArg σ (τ.injective e).symm)
      exact hh.not_ge (hs.inside _ h' _ hi e).le
    exact h _ (mem_inter.mpr ⟨hj,h'⟩) ht
  unfold retainedScore
  rw [e]
  simp only [mem_inter,hi,and_true]

theorem memory_scale_zero (hp : ∀ i, 0 < p i) (L : SplitRows k) (A D : SplitSet k) :
    lowerSurplus L A (memoryScale p D 0) = lowerSurplus L (A ∩ D) p := by
  have e : ∑ j ∈ A, memoryScale p D 0 j = ∑ j ∈ A ∩ D, p j := by
    have he : A ∩ D = A.filter (fun j => j ∈ D) := by ext; simp
    rw [he,sum_filter]
    simp [memoryScale]
  rw [lowerSurplus,lowerSurplus,e]
  congr 1
  apply le_antisymm
  · obtain ⟨ψ,μ,hμ,he⟩ := lowerPress_max L A (memoryScale p D 0)
    rw [he]
    apply le_trans _ (lowerPress_le («π»:=ψ) hμ)
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ A ∩ D
    · rw [memoryScale,ite_eq_left (mem_inter.mp hi).2]
      apply mul_le_mul_of_nonneg_left _ (hp i).le
      simp only [retainedScore,hi,(mem_inter.mp hi).1,↓reduceIte]
      have hh : Equivalence (fun x y => splitLetter L i x = splitLetter L i y) :=
        ⟨fun _ => rfl,fun h => h.symm,fun h h' => h.trans h'⟩
      exact conditioning_nonnegative_law μ hμ.1 _ (keptHistory L ψ (A ∩ D) i)
        (keptHistory L ψ A i) hh keptHistory_equiv keptHistory_equiv
        (fun _ _ h j hj => h j (mem_inter.mp hj).1)
    by_cases hi' : i ∈ D
    · have hi'' : i ∉ A := fun h => hi (mem_inter.mpr ⟨h,hi'⟩)
      simp [retainedScore,hi,hi'']
    simp [memoryScale,retainedScore,hi,hi']
  obtain ⟨ψ,μ,hμ,he⟩ := lowerPress_max L (A ∩ D) p
  obtain ⟨σ,hs⟩ := memory_sort ψ D
  rw [he]
  apply le_trans _ (lowerPress_le («π»:=σ) hμ)
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ D
  · rw [hs.score hi,memoryScale,ite_eq_left hi]
  simp [memoryScale,retainedScore,hi]

end
end Rigidity
