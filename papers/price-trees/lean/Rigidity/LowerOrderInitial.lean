import Rigidity.LowerOrderSorted
import Rigidity.LowerOrderPermutation
import Rigidity.BottomStage

namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

theorem lowerOrder_support {i : Fin k} {x : BitColumn k} :
    supportedBits L (initialSplits i) x ↔ liftBits x ∈ rowSpace L i.val := by
  refine ⟨fun h j hj => ?_,fun h j hj => ?_⟩
  · exact (sub_eq_zero.mp (h j (by simp [initialSplits,hj]))).symm
  simp only [initialSplits,mem_filter,mem_univ,true_and,not_lt] at hj
  exact sub_eq_zero.mpr (h _ hj).symm

theorem lowerOrder_retain {i : Fin k} (hc : canonicalRows L) (ha : legalSplits L i A) :
    retainedScore L π (finitePush (retainedBits L A) q) A = retainedScore L π q A := by
  ext v
  by_cases hv : v ∈ A
  · have h (x y) : keptHistory L π A v (retainedBits L A x) (retainedBits L A y) ↔
        keptHistory L π A v x y := by
      unfold keptHistory
      exact forall_congr' fun j => forall_congr' fun hj => by simp [retainedBits_eq hc ha,hj]
    simp only [retainedScore,hv,↓reduceIte,partitionEntropy_push]
    congr 2
    · funext x y
      exact propext (and_congr (by simp [retainedBits_eq hc ha,hv]) (h x y))
    funext x y
    exact propext (h x y)
  simp [retainedScore,hv]

theorem lowerPress_initial (hc : canonicalRows L) (i : Fin k) (p : Prices k) :
    lowerPress L (initialSplits i) p = splitPressure L i.val p := by
  obtain ⟨π,q,hq,e⟩ := lowerPress_max L (initialSplits i) p
  obtain ⟨τ,_,u,hu,h⟩ := sorted_maximum L i.val p
  refine le_antisymm ?_ ?_
  · have hr : finitePush (retainedBits L (initialSplits i)) q ∈ splitLaws L i.val := by
      refine ⟨pushed_prob _ hq,fun x hx => sum_eq_zero fun y hy => ?_⟩
      exfalso
      apply hx
      simp only [mem_filter] at hy
      rw [←hy.2,←lowerOrder_support]
      intro j hj
      simp [retainedBits_eq hc (initial_legal L i),hj]
    rw [e,←lowerOrder_retain hc (initial_legal L i),retainedScore_initial]
    exact splitPressure_ge L i.val p π hr
  rw [h,←retainedScore_initial]
  exact lowerPress_le hu.1

def lowerImage (π : Equiv.Perm (Slot k)) (A : SplitSet k) := A.image π

theorem lowerImage_mem : π v ∈ lowerImage π A ↔ v ∈ A :=
  by simp [lowerImage]

theorem lowerImage_eq {i : Fin k} (h : ∀ j, j ∈ A ↔ (π j).val < i.val) :
    lowerImage π A = initialSplits i := by
  ext j
  obtain ⟨v,rfl⟩ := π.surjective j
  simp [lowerImage_mem,initialSplits,h]

theorem lowerImage_history (τ : Equiv.Perm (Slot k)) (x y : BitColumn k) :
    keptHistory (permuteRows L π.symm) (π.symm.trans τ) (lowerImage π A) (π v) x y ↔
      keptHistory L τ A v x y := by
  constructor
  · intro h i hi he
    simpa [splitLetter,permuteRows] using h (π i) (lowerImage_mem.mpr hi)
      (by simpa using he)
  intro h j hj he
  obtain ⟨i,rfl⟩ := π.surjective j
  simpa [splitLetter,permuteRows] using h i (lowerImage_mem.mp hj) (by simpa using he)

theorem lowerImage_score (τ : Equiv.Perm (Slot k)) (q : BitColumn k → ℝ) (v : Slot k) :
    retainedScore (permuteRows L π.symm) (π.symm.trans τ) q (lowerImage π A) (π v) =
      retainedScore L τ q A v := by
  have h : keptHistory (permuteRows L π.symm) (π.symm.trans τ) (lowerImage π A) (π v) =
       keptHistory L τ A v := by funext x y; exact propext (lowerImage_history ..)
  have h₁ (x) : splitLetter (permuteRows L π.symm) (π v) x = splitLetter L v x := by
    simp [splitLetter,permuteRows]
  unfold keptHistory at h
  simp only [retainedScore,lowerImage_mem,h₁]
  split
  · congr 2
    · funext x y
      exact propext (and_congr Iff.rfl (lowerImage_history ..))
  rfl

theorem lowerImage_price (τ : Equiv.Perm (Slot k)) (q : BitColumn k → ℝ) :
    priceEval (p ∘ π.symm) (retainedScore (permuteRows L π.symm)
      (π.symm.trans τ) q (lowerImage π A)) = priceEval p (retainedScore L τ q A) := by
  unfold priceEval
  rw [←Equiv.sum_comp π]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,lowerImage_score]

theorem lowerImage_press :
    lowerPress (permuteRows L π.symm) (lowerImage π A) (p ∘ π.symm) = lowerPress L A p := by
  obtain ⟨τ,q,hq,e⟩ := lowerPress_max (permuteRows L π.symm) (lowerImage π A) (p ∘ π.symm)
  obtain ⟨σ,u,hu,h⟩ := lowerPress_max L A p
  refine le_antisymm ?_ ?_
  · have hτ : π.symm.trans (π.trans τ) = τ := by ext; simp
    rw [e,← hτ,lowerImage_price]
    exact lowerPress_le hq
  rw [h,←lowerImage_price (π:=π)]
  exact lowerPress_le hu


end
end Rigidity
