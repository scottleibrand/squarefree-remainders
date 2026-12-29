import Rigidity.PriceCopy
import Rigidity.Orbit
import Rigidity.PressLayers
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k m n : ℕ} {L : SplitRows k} {p q : Prices k} {W : Slot k → List Bool}
  {z d R : ℝ}
variable {M : SplitRows m} {V : Slot m → List Bool} {A : SplitSet m} {u : List Bool}
  {f : Slot m → Slot k} {i j : Slot m}

theorem priceCopy_score (h : SpectralLabels L W) (g : SpectralLabels M V)
    (ha : lowerIdeal M A) (hf : ∀ j ∈ A, W (f j) = u ++ V j)
    {a : Slot k} (e : W a = u) (μ : BitColumn k → ℝ) (hi : i ∈ A)
    {τ : Equiv.Perm (Slot k)} {σ : Equiv.Perm (Slot m)}
    (ho : ∀ j ∈ A, σ i < σ j ↔ τ (f i) < τ (f j)) :
    retainedScore M σ (finitePush (priceCopy M L f a) μ) A i =
      retainedScore L τ μ (A.image f) (f i) := by
  let G := priceCopy M L f a
  have hb (j) (hj : j ∈ A) (x : BitColumn k) :
      splitLetter M j (G x) = splitLetter L (f j) x := by
    unfold splitLetter liftBits
    simp only [G,priceCopy_right g.canonical,priceCopy_left h g ha hf e x hj]
  have he (x y : BitColumn k) :
      (∀ j ∈ A, σ i < σ j → splitLetter M j (G x) = splitLetter M j (G y)) ↔
      (∀ l ∈ A.image f, τ (f i) < τ l → splitLetter L l x = splitLetter L l y) := by
    constructor
    · intro t l hl hlt
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
      rw [←hb j hj,←hb j hj]
      exact t _ hj ((ho _ hj).mpr hlt)
    intro t j hj hj'
    rw [hb _ hj,hb _ hj]
    exact t _ (mem_image_of_mem _ hj) ((ho _ hj).mp hj')
  simp only [retainedScore,hi,mem_image_of_mem f hi,↓reduceIte,partitionEntropy_push]
  congr 2 <;> funext x y <;> apply propext
  · rw [hb _ hi,hb _ hi,he]
  exact he _ _

theorem priceEval_on {μ : BitColumn m → ℝ} {σ : Equiv.Perm (Slot m)} (q : Prices m) :
    priceEval q (retainedScore M σ μ A) =
      ∑ i ∈ A, q i * retainedScore M σ μ A i := by
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  simp [retainedScore,hi]

theorem priceCopy_surplus (h : SpectralLabels L W) (g : SpectralLabels M V)
    (ha : lowerIdeal M A) (hf : ∀ j ∈ A, W (f j) = u ++ V j)
    {a : Slot k} (e : W a = u) {t : ℝ} (ht : 0 < t)
    {b : Prices m} (hp : ∀ j ∈ A, p (f j) = t * b j) :
    lowerSurplus L (A.image f) p ≤ t * lowerSurplus M A b := by
  obtain ⟨τ,μ,hμ,he⟩ := lowerPress_max L (A.image f) p
  have hinj : Set.InjOn f A := by
    intro i hi j hj e'
    apply g.inj
    have hs := congrArg W e'
    rw [hf i hi,hf j hj] at hs
    exact List.append_cancel_left hs
  let rank (i : Slot m) : ℝ := (τ (f i)).val
  obtain ⟨C⟩ := pressCuts_exists (p:=rank) (fun i => Nat.cast_nonneg _)
  have ho (i) (hi : i ∈ A) (j) (hj : j ∈ A) : C.order i < C.order j ↔ τ (f i) < τ (f j) := by
    have hm (i j) (he : C.order i ≤ C.order j) : τ (f i) ≤ τ (f j) :=
      Nat.cast_le.mp (C.ordered i j he)
    exact ⟨fun hlt => (hm i j hlt.le).lt_of_ne
      (fun h' => hlt.ne (congrArg C.order (hinj hi hj (τ.injective h')))),
      fun hlt => lt_of_not_ge fun hc => hlt.not_ge (hm _ _ hc)⟩
  have hu := lowerPress_le (L:=M) (π:=C.order) (A:=A) (p:=b)
    (pushed_prob (priceCopy M L f a) hμ)
  rw [priceEval_on] at hu
  rw [lowerSurplus,he,priceEval_on,sum_image hinj,sum_image hinj,lowerSurplus,mul_sub,show t * ∑ j ∈ A, b j = ∑ j ∈ A, t * b j from mul_sum ..]
  apply sub_le_sub _ (le_of_eq (sum_congr rfl (fun j hj => (hp j hj).symm)))
  apply le_trans _ (mul_le_mul_of_nonneg_left hu ht.le)
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun i hi => by
    rw [priceCopy_score h g ha hf e μ hi (ho i hi),hp i hi,mul_assoc])


end
end Rigidity
