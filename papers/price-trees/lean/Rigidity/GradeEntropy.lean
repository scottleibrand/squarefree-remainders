import Rigidity.GradeAxes

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

open Module
variable {L : SplitRows k} {A : SplitSet k} {p g : Prices k} {q : BitColumn k → ℝ}
  {U : SplitSpace k} {v : Slot k}

def letters (L : SplitRows k) (x : BitColumn k) : SplitVec k := fun i => splitLetter L i x

def lowAxes (A : SplitSet k) (p : Prices k) (r : ℝ) := A.filter fun j => p j < r
def uptoAxes (A : SplitSet k) (p : Prices k) (r : ℝ) := A.filter fun j => p j ≤ r

theorem grade_support (h : gradeLaw L p A g q) {x : BitColumn k} (hx : 0 < q x) :
    supportedBits L A x := by
  by_contra e
  exact hx.ne' (h.2.1 x e)

theorem mirror_coset_imp (h : gradeLaw L p A g q)
    (ho : ∀ i j, splitAncestor L i j → p i < p j) (hv : v ∈ A)
    (hl : axesOf (lowAxes A p (p v)) ≤ U) (hu : U ≤ axesOf (uptoAxes A p (p v)))
    {x y : BitColumn k} (hx : 0 < q x) (hy : 0 < q y)
    (he : letters L x - letters L y ∈ U) :
    flipAxis v (letters L (mirror L v x) - letters L (mirror L v y)) ∈ U := by
  apply (U.sub_mem_iff_left he).mp
  apply hl
  intro j hj
  have hm (z) (hz : 0 < q z) : supportedBits L A (mirror L v z) :=
    grade_support h (by rwa [h.2.2.1 v hv z])
  by_cases hj' : j = v
  · subst j
    have n : ¬ splitAncestor L v v := fun e => e.1.ne rfl
    simp [letters,flipAxis,mirror_sign L v v _ n]
    ring
  by_cases ha : j ∈ A
  · have n : ¬ splitAncestor L j v := fun e => hj (mem_filter.mpr ⟨ha,ho j v e⟩)
    by_cases e : splitAncestor L v j
    · have eq : splitLetter L j x = splitLetter L j y :=
        sub_eq_zero.mp (hu he j (fun ht => (ho v j e).not_ge (mem_filter.mp ht).2))
      simp [letters,flipAxis,hj',mirror_sign L v j _ n,eq]
    simp [letters,flipAxis,hj',Ne.symm hj',mirror_sign L v j _ n,e]
  simp [letters,flipAxis,hj',hm x hx j ha,hm y hy j ha,grade_support h hx j ha,grade_support h hy j ha]

theorem reflected_bounds (v : Slot k) {B C : SplitSet k} (hl : axesOf B ≤ U)
    (hu : U ≤ axesOf C) : axesOf B ≤ reflectSpace v U ∧ reflectSpace v U ≤ axesOf C := by
  refine ⟨fun x hx => hl (axes_stable _ _ x hx),fun x hx => ?_⟩
  have hh := axes_stable v C _ (hu (show flipAxis v x ∈ U from hx))
  rwa [flip_twice] at hh

theorem reflect_off (v : Slot k) {B : SplitSet k} (hu : U ≤ axesOf B) (hv : v ∉ B) :
    reflectSpace v U = U := by
  have e (x : SplitVec k) (hx : x ∈ axesOf B) : flipAxis v x = x := by
    funext i
    by_cases h : i = v
    · subst i; simp [flipAxis,hx v hv]
    simp [flipAxis,h]
  ext x
  constructor
  · intro h
    have hx := e _ (hu (show flipAxis v x ∈ U from h))
    rw [flip_twice] at hx
    exact hx.symm ▸ (show flipAxis v x ∈ U from h)
  intro h
  change flipAxis v x ∈ U
  rwa [e x (hu h)]

theorem reflected_entropy (h : gradeLaw L p A g q)
    (ho : ∀ i j, splitAncestor L i j → p i < p j) (v : Slot k)
    (hl : axesOf (lowAxes A p (p v)) ≤ U) (hu : U ≤ axesOf (uptoAxes A p (p v))) :
    quotH q (letters L) (reflectSpace v U) = quotH q (letters L) U := by
  by_cases hv : v ∈ A
  · have ep : finitePush (mirror L v) q = q := by
      funext x
      unfold finitePush
      rw [sum_filter,sum_eq_single (mirror L v x)]
      · simp [(mirror_twice L v) _, h.2.2.1 v hv]
      · intro y _ hy
        exact ite_eq_right (fun e => hy (((mirror_twice L v y).symm).trans (congrArg _ e)))
      simp
    unfold quotH
    conv_rhs => rw [← ep,partitionEntropy_push]
    rw [← entropy_on_support q h.1.1 _,← entropy_on_support q h.1.1
      (fun x y => sameCoset (letters L) U (mirror L v x) (mirror L v y))]
    congr 1
    funext x y
    apply propext
    have hx : 0 < q (mirror L v x.val) := by rw [h.2.2.1 v hv]; exact x.property
    have hy : 0 < q (mirror L v y.val) := by rw [h.2.2.1 v hv]; exact y.property
    obtain ⟨hl',hu'⟩ := reflected_bounds v hl hu
    constructor
    · intro e
      have he := mirror_coset_imp h ho hv hl' hu' x.property y.property e
      rw [reflectSpace,Submodule.mem_comap,flip_twice] at he
      exact he
    intro e
    have he := mirror_coset_imp h ho hv hl hu hx hy e
    rw [mirror_twice L v _,mirror_twice L v _] at he
    exact he
  rw [reflect_off v hu (fun he => hv (mem_filter.mp he).1)]

theorem axis_entropy (h : gradeLaw L p A g q) (B : SplitSet k) :
    quotH q (letters L) (axesOf B) = obsH L q (A \ B) := by
  unfold quotH obsH
  rw [← entropy_on_support q h.1.1 _,← entropy_on_support q h.1.1 (sees L (A \ B))]
  congr 1
  funext x y
  refine propext ⟨fun e i hi => sub_eq_zero.mp (e i (mem_sdiff.mp hi).2),fun e i hi => ?_⟩
  by_cases ha : i ∈ A
  · exact sub_eq_zero.mpr (e i (mem_sdiff.mpr ⟨ha,hi⟩))
  exact sub_eq_zero.mpr ((grade_support h x.property _ ha).trans (grade_support h y.property _ ha).symm)

theorem axis_entropy_gain (h : gradeLaw L p A g q) (r : ℝ) {B : SplitSet k}
    (_hl : lowAxes A p r ⊆ B) (hu : B ⊆ uptoAxes A p r) :
    ∑ v ∈ uptoAxes A p r \ B, g v ≤
      quotH q (letters L) (axesOf B) - quotH q (letters L) (axesOf (uptoAxes A p r)) := by
  rw [axis_entropy h,axis_entropy h]
  have e : (uptoAxes A p r \ B) ∪ (A \ uptoAxes A p r) = A \ B := by
    have hi : uptoAxes A p r ⊆ A := filter_subset ..
    ext; grind
  rw [← e]
  apply h.2.2.2
  · exact (sdiff_subset).trans (filter_subset ..)
  intro v hv j hj
  obtain ⟨hj,he⟩ := mem_sdiff.mp hj
  exact lt_of_le_of_lt (mem_filter.mp (mem_sdiff.mp hv).1).2
    (lt_of_not_ge fun ht => he (mem_filter.mpr ⟨hj,ht⟩))

end
end Rigidity
