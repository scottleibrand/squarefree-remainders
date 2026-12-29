import Rigidity.LowerOrderPressure

namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

theorem lowerOrder_sum (hq : q ∈ probVectors (BitColumn k)) (hs : B ⊆ A)
    (hh : ∀ i ∈ B, ∀ j ∈ A, π i < π j → j ∈ B) :
    ∑ v ∈ B, retainedScore L π q A v = obsH L q B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|hne
    · simpa [obsH] using (pressEntropy_const q hq.2 (A:=sees L ∅)
        (fun _ _ _ _ _ h => False.elim (notMem_empty _ h))).symm
    obtain ⟨v,hv,hmin⟩ := B.exists_min_image π hne
    have h₁ (i) (hi : i ∈ B.erase v) : π v < π i :=
      lt_of_le_of_ne (hmin i (mem_erase.mp hi).2) (π.injective.ne (mem_erase.mp hi).1.symm)
    have h₂ (i) (hi : i ∈ A) (ht : π v < π i) : i ∈ B.erase v :=
      mem_erase.mpr ⟨fun e => ht.ne (congrArg π e.symm),hh _ hv _ hi ht⟩
    have e : keptHistory L π A v = sees L (B.erase v) := by
      funext x y
      exact propext ⟨fun h j hj => h _ (hs (mem_of_mem_erase hj)) (h₁ j hj),
        fun h j hj hp => h _ (h₂ j hj hp)⟩
    have e' : (fun x y => splitLetter L v x = splitLetter L v y ∧
        sees L (B.erase v) x y) = sees L B := by
      funext x y
      refine propext ⟨fun h i hi => ?_,fun h =>
        ⟨h v hv,fun i hi => h _ (mem_of_mem_erase hi)⟩⟩
      by_cases h' : i = v
      · subst i; exact h.1
      exact h.2 i (mem_erase.mpr ⟨h',hi⟩)
    have hi := ih (B.erase v) (erase_ssubset hv) ((erase_subset _ _).trans hs)
      (fun i hi j hj ht => h₂ j hj ((h₁ i hi).trans ht))
    rw [←add_sum_erase _ _ hv,hi]
    rw [←e] at e'
    unfold keptHistory at e e'
    simp only [retainedScore,hs hv,↓reduceIte,e,e',obsH,sub_add_cancel]

theorem lowerOrder_equal {τ : Equiv.Perm (Slot k)}
    (hq : q ∈ probVectors (BitColumn k)) (hs : B ⊆ A)
    (hh : ∀ i ∈ B, ∀ j ∈ A, π i < π j → j ∈ B)
    (ht : ∀ i ∈ B, ∀ j ∈ A, τ i < τ j → j ∈ B)
    (hp : ∀ i j, p i < p j → π i < π j)
    (hp' : ∀ i j, p i < p j → τ i < τ j) :
    ∑ v ∈ B, p v * retainedScore L π q A v =
      ∑ v ∈ B, p v * retainedScore L τ q A v := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨v,hv,hmin⟩ := B.exists_min_image p hne
    let C := B.filter (fun u => p v < p u)
    have hC : C ⊂ B := ⟨filter_subset _ _,fun h => lt_irrefl _ (mem_filter.mp (h hv)).2⟩
    have hc := ih C hC (hC.1.trans hs)
      (fun i hi j hj h => mem_filter.mpr ⟨hh i (mem_filter.mp hi).1 j hj h,
        (mem_filter.mp hi).2.trans_le (le_of_not_gt fun e => h.not_ge (hp j i e).le)⟩)
      (fun i hi j hj h => mem_filter.mpr ⟨ht i (mem_filter.mp hi).1 j hj h,
        (mem_filter.mp hi).2.trans_le (le_of_not_gt fun e => h.not_ge (hp' j i e).le)⟩)
    have aux (g : Prices k) : ∑ u ∈ B, p u * g u =
        p v * (∑ u ∈ B, g u) + ∑ u ∈ C, p u * g u - p v * ∑ u ∈ C, g u := by
      unfold C
      simp only [mul_sum,sum_filter,←sum_add_distrib,←sum_sub_distrib]
      exact sum_congr rfl fun u hu => by
        rcases (hmin _ hu).eq_or_lt with e|e
        · simp [e]
        simp [e]
    have hsum := (lowerOrder_sum (L:=L) hq hs hh).trans (lowerOrder_sum hq hs ht).symm
    have hsum' : ∑ u ∈ C, retainedScore L π q A u = ∑ u ∈ C, retainedScore L τ q A u := by
      refine (lowerOrder_sum hq (hC.1.trans hs) ?_).trans
        (lowerOrder_sum hq (hC.1.trans hs) ?_).symm
      · exact fun i hi j hj h => mem_filter.mpr ⟨hh i (mem_filter.mp hi).1 j hj h,
          (mem_filter.mp hi).2.trans_le (le_of_not_gt fun e => h.not_ge (hp j i e).le)⟩
      exact fun i hi j hj h => mem_filter.mpr ⟨ht i (mem_filter.mp hi).1 j hj h,
        (mem_filter.mp hi).2.trans_le (le_of_not_gt fun e => h.not_ge (hp' j i e).le)⟩
    rw [aux,aux (retainedScore L τ q A),hsum,hsum',hc]

theorem lowerOrder_initial {i : Fin k} (p : Prices k)
    (hπ : ∀ i j, p i < p j → π i < π j) :
    ∃ q ∈ splitLaws L i.val, priceEval p (splitGradient L i.val π q) = splitPressure L i.val p := by
  obtain ⟨τ,hτ,q,hq,e⟩ := sorted_maximum L i.val p
  have h₁ (σ) : priceEval p (splitGradient L i.val σ q) =
      ∑ v ∈ initialSplits i, p v * retainedScore L σ q (initialSplits i) v := by
    rw [← retainedScore_initial]
    exact (sum_subset (subset_univ _) (fun j _ hj => by simp [retainedScore,hj])).symm
  refine ⟨q,hq,?_⟩
  rw [e]
  change priceEval p _ = priceEval p (splitGradient L i.val τ q)
  rw [h₁,h₁]
  exact lowerOrder_equal hq.1 Subset.rfl (fun _ _ _ h _ => h) (fun _ _ _ h _ => h) hπ hτ


end
end Rigidity
