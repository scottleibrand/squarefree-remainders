import Rigidity.VariationalInputs
import Rigidity.EntropyTopology

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} (L : SplitRows k) (n : ℕ)

theorem splitLaws_nonempty : (splitLaws L n).Nonempty := by
  let z : BitColumn k := fun _ => false
  refine ⟨fun x => if x = z then 1 else 0,⟨fun i => ?_,?_⟩,?_⟩
  · dsimp; split <;> norm_num
  · simp
  · intro x hx
    have h : x ≠ z := by
      rintro rfl
      apply hx
      have he : liftBits z = 0 := by ext; simp [liftBits,z]
      rw [he]
      exact Submodule.zero_mem _
    simp [h]

theorem splitLaws_compact : IsCompact (splitLaws L n) := by
  have e : splitLaws L n = probVectors (BitColumn k) ∩
      ⋂ x, ⋂ (_ : liftBits x ∉ rowSpace L n), {q | q x = (0:ℝ)} := by
    ext; simp [splitLaws]
  rw [e]
  exact (probVectors_compact _).inter_right (isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const)

theorem splitGradient_continuous (π : Equiv.Perm (Slot k)) :
    Continuous (splitGradient L n π) := by
  apply continuous_pi
  intro v
  have e : Equivalence (splitLater L n π v) :=
    ⟨fun _ _ _ _ => rfl,fun h i hi hp => (h i hi hp).symm,
      fun h h' i hi hp => (h i hi hp).trans (h' i hi hp)⟩
  have d : Equivalence (fun x y => splitLetter L v x = splitLetter L v y) :=
    ⟨fun _ => rfl,fun h => h.symm,fun h h' => h.trans h'⟩
  unfold splitGradient
  by_cases h : v.val < n
  · simp only [h,↓reduceIte]
    exact (partitionEntropy_continuous (jointEquiv _ _ d e)).sub
      (partitionEntropy_continuous e)
  simp [h,continuous_const]

def gradientSet : Set (Prices k) := ⋃ π, splitGradient L n π '' splitLaws L n

theorem gradientSet_compact : IsCompact (gradientSet L n) :=
  isCompact_iUnion fun π => (splitLaws_compact L n).image (splitGradient_continuous L n π)

theorem gradientSet_nonempty : (gradientSet L n).Nonempty := by
  obtain ⟨q,hq⟩ := splitLaws_nonempty L n
  exact ⟨_,Set.mem_iUnion.mpr ⟨1,q,hq,rfl⟩⟩

theorem splitPressure_image (p : Prices k) :
    splitPressure L n p = sSup ((fun g : Prices k => ∑ i, p i * g i) '' gradientSet L n) := by
  unfold splitPressure
  congr 1
  ext x
  constructor
  · rintro ⟨π,q,hq,rfl⟩
    exact ⟨_,Set.mem_iUnion.mpr ⟨π,q,hq,rfl⟩,rfl⟩
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨π,q,hq,rfl⟩ := Set.mem_iUnion.mp hg
    exact ⟨π,q,hq,rfl⟩

theorem splitPressure_max (p : Prices k) :
    ∃ g ∈ gradientSet L n, splitPressure L n p = ∑ i, p i * g i := by
  obtain ⟨g,hg,he,_⟩ := (gradientSet_compact L n).exists_sSup_image_eq_and_ge
    (gradientSet_nonempty L n)
    (f := fun g => ∑ i, p i * g i) (by fun_prop)
  exact ⟨g,hg,(splitPressure_image L n p).trans he⟩

theorem splitPressure_support (p : Prices k) {g : Prices k} (hg : g ∈ gradientSet L n) :
    ∑ i, p i * g i ≤ splitPressure L n p := by
  rw [splitPressure_image]
  exact le_csSup ((gradientSet_compact L n).image
    (show Continuous fun g : Prices k => ∑ i, p i * g i by fun_prop)).bddAbove
      ⟨g,hg,rfl⟩

theorem splitPressure_ge (p : Prices k) (π : Equiv.Perm (Slot k))
    {q : BitColumn k → ℝ} (hq : q ∈ splitLaws L n) :
    ∑ i, p i * splitGradient L n π q i ≤ splitPressure L n p :=
  splitPressure_support L n p (Set.mem_iUnion.mpr ⟨π,q,hq,rfl⟩)

theorem splitPressure_continuous : Continuous (splitPressure L n) := by
  rw [funext (splitPressure_image L n)]
  apply IsCompact.continuous_sSup (gradientSet_compact L n)
  change Continuous (fun a : Prices k × Prices k => ∑ i, a.1 i * a.2 i)
  fun_prop

end
end Rigidity
