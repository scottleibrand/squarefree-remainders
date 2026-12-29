import Rigidity.LowerQuantChild
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k r : ℕ}

variable {L : SplitRows k} {A : SplitSet k} {v u w : Slot k} {τ : Equiv.Perm (Slot k)}
    {q : BitColumn k → ℝ}

def lowerOpen (L : SplitRows k) (A : SplitSet k) (u : Slot k) (x : BitColumn k) :=
  childFree L A u false x ∧ childFree L A u true x

def lowerIdle (L : SplitRows k) (A : SplitSet k) (u : Slot k) (x : BitColumn k) :=
  lowerOpen L A u x ∧ splitLetter L u x = 0

theorem lower_idle_of_free (hu : splitAncestor L v u) (ha : u ∈ A) {x : BitColumn k}
    (h : childFree L A v (lowerSide L v u) x) : lowerIdle L A u x := by
  have he (b) : childFree L A u b x :=
    fun j hj ht _ => h j hj (hu.trans_child ht).1 (hu.trans_child ht).2
  exact ⟨⟨he _,he _⟩,h u ha hu rfl⟩

theorem lower_idle_kept (ht : ∀ i j, splitAncestor L i j → τ i < τ j)
    (hw : τ u < τ w) (ha : w ∈ A) {x y : BitColumn k} (h : keptHistory L τ A u x y) :
    lowerIdle L A w x ↔ lowerIdle L A w y := by
  have hh : keptHistory L τ A w x y := fun j hj e => h j hj (hw.trans e)
  exact and_congr (and_congr (childFree.congr ht hh) (childFree.congr ht hh))
    (by rw [h w ha hw])

theorem lower_idle_split (hq : q ∈ probVectors (BitColumn k))
    (ht : ∀ i j, splitAncestor L i j → τ i < τ j)
    (hl : ∀ x, 0 < q x → branchLaw (childFree L A u false x)
      (childFree L A u true x) (retainedAtoms L τ q A u x))
    {g : BitColumn k → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hf : ∀ x y, keptHistory L τ A u x y → g x = g y) :
    (∑ x, q x * (g x * freeCount (lowerIdle L A u x))) ≤
      (∑ x, q x*g x)/2 := by
  let f (x) := if lowerOpen L A u x then g x else 0
  have he (x y) (h : keptHistory L τ A u x y) : f x = f y := by
    have hh : lowerOpen L A u x ↔ lowerOpen L A u y :=
      and_congr (childFree.congr ht h) (childFree.congr ht h)
    simp only [f,hh,hf x y h]
  have hid (x) : g x * freeCount (lowerIdle L A u x) =
      if splitLetter L u x = 0 then f x else 0 := by
    by_cases a : lowerOpen L A u x <;> by_cases b : splitLetter L u x = 0 <;>
      simp [freeCount,lowerIdle,a,b,f]
  simp_rw [hid]
  rw [←retainedAtoms_sum he hq.1,div_eq_mul_inv,sum_mul]
  refine sum_le_sum fun x _ => ?_
  rcases (hq.1 x).eq_or_lt with hx|hx
  · simp [←hx]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hx.le
  by_cases ho : lowerOpen L A u x
  · simp only [f,ho,↓reduceIte]
    rw [← one_div]
    linarith [mul_le_mul_of_nonneg_left ((hl x hx).bounds.2.2.2.2 ho) (hg x)]
  simp only [f,ho,↓reduceIte,zero_mul]
  exact mul_nonneg (hg x) (by norm_num)

theorem lower_score_forced {f g : Prop} {r : Fin 3 → ℝ}
    (h : branchLaw f g r) (hf : ¬f) (hg : ¬g) : reverseEntropy r = 0 := by
  simp only [branchLaw,hf,hg,false_and,or_self,↓reduceIte,false_implies,true_and] at h
  obtain ⟨σ,hσ⟩ := h
  rw [show (0:ℝ) = reverseEntropy (stepProb .forced) by rw [step_entropy]; rfl]
  unfold reverseEntropy
  simp_rw [hσ]
  congr 1
  exact Equiv.sum_comp σ (fun a =>
    let t := stepProb .forced a
    t * log t)


end
end Rigidity
