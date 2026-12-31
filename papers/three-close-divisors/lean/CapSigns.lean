import CapAtom
namespace CapHistory
open Finset PowerBoxes Real
noncomputable section

def flipSet (S : Finset ℕ) (h : Hist) (U : Finset ℕ) :=
  S.filter fun i => if h i < 0 then i ∉ U else i ∈ U

lemma flipBack {S U : Finset ℕ} (h : Hist) (hu : U ⊆ S) :
    flipSet S h (flipSet S h U) = U := by
  ext i
  by_cases hi : i ∈ S
  · by_cases a : h i < 0 <;> simp [flipSet,hi,a]
  simp [flipSet,hi,show i ∉ U from fun z => hi (hu z)]

lemma flipValue {S U : Finset ℕ} (h : Hist) (hu : U ⊆ S) :
    (∑ i ∈ flipSet S h U, |h i|) =
      (∑ i ∈ U, h i) + ∑ i ∈ S, (if h i < 0 then -h i else 0) := by
  have e : (∑ i ∈ S, if i ∈ U then h i else 0) = ∑ i ∈ U, h i := by
    rw [sum_ite_mem,inter_eq_right.mpr hu]
  rw [← e,← sum_add_distrib,flipSet,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : h i < 0
  · by_cases b : i ∈ U <;> simp [a,b,abs_of_neg a]
  by_cases b : i ∈ U <;> simp [a,b,abs_of_nonneg (not_lt.mp a)]

/-- Toggling all negative positions is a bijection of the indexed
subsets and translates every sum by the same amount. -/
theorem signedFree {S : Finset ℕ} {h : Hist} {W : ℝ}
    (f : Free W S (fun i => |h i|)) : Free W S h := by
  intro U hu V hv X hx a b c
  have ne {I J : Finset ℕ} (i : I ⊆ S) (j : J ⊆ S) (d : I ≠ J) :
      flipSet S h I ≠ flipSet S h J := by
    intro e
    exact d ((flipBack h i).symm.trans ((congrArg (flipSet S h) e).trans (flipBack h j)))
  have z := f (flipSet S h U) (filter_subset ..) (flipSet S h V) (filter_subset ..)
    (flipSet S h X) (filter_subset ..) (ne hu hv a) (ne hu hx b) (ne hv hx c)
  simpa only [flipValue h hu,flipValue h hv,flipValue h hx,add_sub_add_right_eq_sub] using z

lemma freePull {S P : Finset ℕ} {W : ℝ} {g h : Hist} {r : ℕ → ℕ}
    (map : ∀ j ∈ S, r j ∈ P) (inj : Set.InjOn r ↑S) (val : ∀ j ∈ S, g (r j) = h j)
    (f : Free W P g) : Free W S h := by
  intro U hu V hv X hx a b c
  have sub {I : Finset ℕ} (hi : I ⊆ S) : I.image r ⊆ P :=
    image_subset_iff.mpr (fun i z => map i (hi z))
  have restore {I : Finset ℕ} (hi : I ⊆ S) :
      S.filter (fun j => r j ∈ I.image r) = I := by
    ext j
    constructor
    · intro z
      obtain ⟨sj,rj⟩ := mem_filter.mp z
      obtain ⟨i,si,e⟩ := mem_image.mp rj
      exact (inj (hi si) sj e) ▸ si
    exact fun sj => mem_filter.mpr ⟨hi sj,mem_image_of_mem _ sj⟩
  have ne {I J : Finset ℕ} (i : I ⊆ S) (j : J ⊆ S) (d : I ≠ J) :
      I.image r ≠ J.image r := fun e => d (by rw [← restore i,← restore j,e])
  have eq {I : Finset ℕ} (i : I ⊆ S) : (∑ j ∈ I.image r, g j) = ∑ j ∈ I, h j := by
    rw [sum_image (inj.mono (show (↑I : Set ℕ) ⊆ ↑S from fun _ z => i z))]
    exact sum_congr rfl fun j z => val j (i z)
  have z := f _ (sub hu) _ (sub hv) _ (sub hx) (ne hu hv a) (ne hu hx b) (ne hv hx c)
  simpa only [eq hu,eq hv,eq hx] using z

end
end CapHistory
#print axioms CapHistory.signedFree
#print axioms CapHistory.freePull
