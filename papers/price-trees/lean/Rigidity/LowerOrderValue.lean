import Rigidity.LowerOrderMax
import Rigidity.BottomPrices
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}


theorem lowerCone.sorted (hp : lowerCone L p) :
    ∃ τ : Equiv.Perm (Slot k), ∀ i j, p i < p j → τ i < τ j := by
  obtain ⟨C⟩ := pressCuts_exists (fun i => (hp.1 i).le)
  exact ⟨C.order,fun i j h => lt_of_not_ge (fun e => h.not_ge (C.ordered _ _ e))⟩

theorem lowerCone.ord (hp : lowerCone L p) (h : ∀ i j, p i < p j → π i < π j) :
    lowerOrder L π := fun i j he => h i j (by linarith [hp.1 i,hp.2 _ _ he])

theorem lowerIdeal.full (ha : lowerIdeal L A) (hk : 2 ≤ k) :
    legalSplits L (⟨k-1,by omega⟩ : Fin k) A :=
  ha.legal (fun j _ => mem_filter.mpr ⟨mem_univ _,j.isLt⟩)

theorem lowerIdeal.bottom (ha : lowerIdeal L A) (hv : v ∉ A) :
    splitBottom L v (insert v A) := by
  intro i hi h
  rcases mem_insert.mp hi with rfl|hi
  · exact (lt_irrefl _ h.1.1)
  exact hv (ha _ _ h.1 hi)

theorem lowerOrder_supported (hq : ∀ x, ¬ supportedBits L A x → q x = 0)
    (hs : A ⊆ B) :
    retainedScore L π q A = retainedScore L π q B := by
  have he (x) (hx : q x ≠ 0) (i) (hi : i ∉ A) : splitLetter L i x = 0 :=
    (by_contra fun e => hx (hq x e) : supportedBits L A x) i hi
  ext v
  have hh (x) (hx : q x ≠ 0) (y) (hy : q y ≠ 0) :
      keptHistory L π A v x y ↔ keptHistory L π B v x y := by
    refine ⟨fun h j hj ht => ?_,fun h j hj => h _ (hs hj)⟩
    by_cases h' : j ∈ A
    · exact h j h' ht
    rw [he x hx j h',he y hy j h']
  by_cases hv : v ∈ A
  · simp only [retainedScore,hv,hs hv,↓reduceIte]
    exact congrArg₂ (·-·) (pressEntropy_congr q fun x hx y hy =>
      and_congr Iff.rfl (hh x hx y hy)) (pressEntropy_congr q hh)
  by_cases hb : v ∈ B
  · simp only [retainedScore,hv,hb,↓reduceIte]
    exact (sub_eq_zero.mpr (pressEntropy_congr _ fun x hx y hy =>
      and_iff_right ((he x hx v hv).trans (he y hy v hv).symm))).symm
  simp [retainedScore,hv,hb]

theorem lowerPress_mono (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : lowerCone L p) (ha : lowerIdeal L A) (hs : A ⊆ B) :
    lowerPress L A p ≤ lowerPress L B p := by
  obtain ⟨π,hπ⟩ := hp.sorted
  obtain ⟨q,hq,hsu,he,_⟩ := lowerOrderMax_proof hk hc hp ha hπ
  rw [he,lowerOrder_supported hsu hs]
  exact lowerPress_le hq

def lowerGradient (L : SplitRows k) (π : Equiv.Perm (Slot k)) (q : BitColumn k → ℝ)
    (A : SplitSet k) (v : Slot k) := if v ∈ A then retainedScore L π q A v - 1 else 0

theorem lowerGradient_value :
    priceEval p (lowerGradient L π q A) = priceEval p (retainedScore L π q A) -
      ∑ v ∈ A, p v := by
  have h : ∑ v ∈ A, p v = ∑ v, if v ∈ A then p v else 0 := by simp
  rw [h,priceEval,priceEval,←sum_sub_distrib]
  exact sum_congr rfl fun v _ => by
    by_cases e : v ∈ A
    · simp [lowerGradient,e,mul_sub]
    simp [lowerGradient,e,retainedScore]

theorem lowerGradient_le (hq : q ∈ probVectors (BitColumn k)) :
    priceEval p (lowerGradient L π q A) ≤ lowerSurplus L A p := by
  rw [lowerGradient_value]
  exact sub_le_sub_right (lowerPress_le hq) _

theorem lowerGradient_step {p' : Prices k}
    (h : ∀ i ∈ A, p' i = p i) :
    priceEval p' (lowerGradient L π q (insert v A)) =
      priceEval p (lowerGradient L π q (insert v A)) +
        (p' v - p v) * (retainedScore L π q (insert v A) v - 1) := by
  rw [←sub_eq_iff_eq_add',priceEval,priceEval,←sum_sub_distrib,sum_eq_single v]
  · simp [lowerGradient,sub_mul]
  · intro j _ hj
    by_cases he : j ∈ A
    · simp [h _ he]
    simp [lowerGradient,he,hj]
  simp

theorem lowerSurplus_progress (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : lowerCone L p) (ha : lowerIdeal L A) (hv : v ∉ A)
    (hb : lowerIdeal L (insert v A)) {p' : Prices k}
    (h : ∀ i ∈ A, p' i = p i) (hle : p v ≤ p' v) :
    lowerSurplus L (insert v A) p + (p' v-p v) * (39/1000) ≤ lowerSurplus L (insert v A) p' := by
  obtain ⟨π,hπ⟩ := hp.sorted
  obtain ⟨q,hq,_,he,hl⟩ := lowerOrderMax_proof hk hc hp hb hπ
  have hh := (bottom_score (hb.full hk) (ha.bottom hv) (mem_insert_self ..) hq
    (hl _ Subset.rfl hb _ (mem_insert_self ..))).1
  apply le_trans _ (lowerGradient_le (L:=L) (π:=π) hq)
  rw [lowerGradient_step h,lowerGradient_value,←he]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (by linarith [Real.log_two_gt_d9]) (sub_nonneg.mpr hle)) _


end
end Rigidity
