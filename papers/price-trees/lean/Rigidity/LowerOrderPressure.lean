import Rigidity.LowerOrderInputs

namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

def lowerGradSet (L : SplitRows k) (A : SplitSet k) : Set (Prices k) :=
  ⋃ τ, (fun μ => retainedScore L τ μ A) '' probVectors (BitColumn k)

theorem lowerGrad_compact (L : SplitRows k) (A : SplitSet k) :
    IsCompact (lowerGradSet L A) := by
  apply isCompact_iUnion
  intro τ
  apply (probVectors_compact _).image
  apply continuous_pi
  intro i
  have e : Equivalence (keptHistory L τ A i) := keptHistory_equiv
  have d : Equivalence (fun x y => splitLetter L i x = splitLetter L i y) :=
    ⟨fun _ => rfl,fun h => h.symm,fun h h' => h.trans h'⟩
  by_cases h : i ∈ A
  · simp only [retainedScore,h,↓reduceIte]
    exact (partitionEntropy_continuous (jointEquiv _ _ d e)).sub (partitionEntropy_continuous e)
  simp [retainedScore,h,continuous_const]

theorem lowerPress_image (L : SplitRows k) (A : SplitSet k) (p : Prices k) :
    lowerPress L A p = sSup (priceEval p '' lowerGradSet L A) := by
  unfold lowerPress
  congr 1
  ext x
  constructor
  · rintro ⟨π,q,hq,rfl⟩
    exact ⟨_,Set.mem_iUnion.mpr ⟨π,q,hq,rfl⟩,rfl⟩
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨π,q,hq,rfl⟩ := Set.mem_iUnion.mp hg
    exact ⟨π,q,hq,rfl⟩

theorem lowerPress_max (L : SplitRows k) (A : SplitSet k) (p : Prices k) :
    ∃ (π : Equiv.Perm (Slot k)) (q : BitColumn k → ℝ), q ∈ probVectors (BitColumn k) ∧
      lowerPress L A p = priceEval p (retainedScore L π q A) := by
  obtain ⟨q,hq⟩ := splitLaws_nonempty L 0
  have h : (lowerGradSet L A).Nonempty := ⟨_,Set.mem_iUnion.mpr ⟨1,q,hq.1,rfl⟩⟩
  obtain ⟨g,hg,e,_⟩ := (lowerGrad_compact L A).exists_sSup_image_eq_and_ge
    h (f:= priceEval p) (by unfold priceEval;fun_prop)
  obtain ⟨σ,z,hz,rfl⟩ := Set.mem_iUnion.mp hg
  exact ⟨σ,z,hz,(lowerPress_image L A p).trans e⟩

theorem lowerPress_le (hq : q ∈ probVectors (BitColumn k)) :
    priceEval p (retainedScore L π q A) ≤ lowerPress L A p := by
  rw [lowerPress_image]
  exact le_csSup ((lowerGrad_compact L A).image
    (show Continuous (priceEval p) by unfold priceEval;fun_prop)).bddAbove
      ⟨_,Set.mem_iUnion.mpr ⟨π,q,hq,rfl⟩,rfl⟩

theorem lowerPress_continuous (L : SplitRows k) (A : SplitSet k) :
    Continuous (lowerPress L A) := by
  rw [funext (lowerPress_image L A)]
  apply IsCompact.continuous_sSup (lowerGrad_compact L A)
  change Continuous (fun a : Prices k × Prices k => ∑ i, a.1 i * a.2 i)
  fun_prop

theorem lowerPress_congr {p' : Prices k} (h : ∀ v ∈ A, p v = p' v) :
    lowerPress L A p = lowerPress L A p' := by
  rw [lowerPress_image,lowerPress_image]
  congr 1
  exact Set.image_congr fun g hg => by
    obtain ⟨π,q,hq,rfl⟩ := Set.mem_iUnion.mp hg
    refine sum_congr rfl fun i _ => ?_
    by_cases e : i ∈ A
    · rw [h i e]
    simp [retainedScore,e]

theorem lowerSurplus_congr {p' : Prices k} (h : ∀ v ∈ A, p v = p' v) :
    lowerSurplus L A p = lowerSurplus L A p' :=
  congrArg₂ (·-·) (lowerPress_congr h) (sum_congr rfl h)

theorem lowerPress_scale {t : ℝ} (ht : 0 ≤ t) {p' : Prices k} (he : ∀ v, p' v = t * p v) :
    lowerPress L A p' = t * lowerPress L A p := by
  obtain ⟨π,q,hq,eq⟩ := lowerPress_max L A p
  obtain ⟨τ,u,hu,eu⟩ := lowerPress_max L A p'
  have h (f : Prices k) : priceEval p' f = t * priceEval p f := by
    simp only [priceEval,he,mul_assoc,mul_sum]
  exact le_antisymm ((eu.trans (h _)).trans_le
    (mul_le_mul_of_nonneg_left (lowerPress_le hu) ht))
    (by rw [eq,← h]; exact lowerPress_le hq)


end
end Rigidity
