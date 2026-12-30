import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace StefBallot
open MeasureTheory Finset Filter
/-- Prefix of a cyclic rotation, written using only the original prefixes. -/
def rotated (f : ℕ → ℝ) (n j i : ℕ) :=
  if j+i ≤ n then f (j+i)-f j else f n - f j + f (j+i-n) - f 0

theorem rotate (f : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (endpt : f n ≤ f 0) :
    ∃ j < n, ∀ i ≤ n, rotated f n j i ≤ 0 := by
  obtain ⟨j,hj,hm⟩ := exists_max_image (range n) f (nonempty_range_iff.mpr hn.ne')
  have bound : ∀ i ≤ n, f i ≤ f j := by
    intro i hi
    rcases hi.eq_or_lt with h|h
    · subst i; exact endpt.trans (hm 0 (mem_range.mpr hn))
    exact hm i (mem_range.mpr h)
  have h := mem_range.mp hj
  refine ⟨j,h,?_⟩
  intro i hi
  unfold rotated
  split
  next e => exact sub_nonpos.mpr (bound _ e)
  next => linarith [bound (j+i-n) (by omega)]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Only the endpoint slice needs rotation invariance. -/
theorem rotateMass (F : Ω → ℕ → ℝ) {n : ℕ} (hn : 0 < n) (endpoints : Set Ω)
    (h : ∀ x ∈ endpoints, F x n ≤ F x 0)
    (P : ℝ)
    (inv : ∀ j < n, μ.real {x | x ∈ endpoints ∧ ∀ i ≤ n, rotated (F x) n j i ≤ 0} ≤ P) :
    μ.real endpoints ≤ n*P := by
  let good := fun j => {x | x ∈ endpoints ∧ ∀ i ≤ n, rotated (F x) n j i ≤ 0}
  have sub : endpoints ⊆ ⋃ j ∈ range n, good j := by
    intro x hx
    obtain ⟨j,hj,he⟩ := rotate _ hn (h x hx)
    exact Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr hj,hx,he⟩
  apply ((measureReal_mono sub (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le _ _)).trans
  simpa using (sum_le_sum (s:=range n) (f:=fun j => μ.real (good j)) (g:=fun _ => P)
    (fun j hj => inv j (mem_range.mp hj)))

/-- Retain paths obeying both the signed-sum cost and the product budget.
The costs may be arbitrarily dependent. -/
theorem retain (B : Set Ω) (u v : Ω → ℝ) (K P : ℝ)
    (hk : 0 < K) (mass : 2*P ≤ μ.real B)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (iu : IntegrableOn u B μ) (iv : IntegrableOn v B μ)
    (cost : (∫ x in B, u x ∂μ) + (∫ x in B, v x ∂μ) ≤ K*P) :
    P ≤ μ.real {x | x ∈ B ∧ u x ≤ K ∧ v x ≤ K} := by
  let f := fun x => u x + v x
  let bad := {x | K ≤ f x}
  let good := {x | x ∈ B ∧ u x ≤ K ∧ v x ≤ K}
  have mark := mul_meas_ge_le_integral_of_nonneg
    (μ:=μ.restrict B) (f:=f) (Eventually.of_forall (fun x => add_nonneg (hu x) (hv x))) (iu.add iv) K
  have sub : B ⊆ good ∪ (bad ∩ B) := by
    intro x hx
    by_cases e : u x ≤ K ∧ v x ≤ K
    · exact Or.inl ⟨hx,e⟩
    refine Or.inr ⟨?_,hx⟩
    change K ≤ u x + v x
    by_contra! h
    exact e ⟨by linarith [hv x],by linarith [hu x]⟩
  have bm : μ.real (bad ∩ B) ≤ (μ.restrict B).real bad := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact Measure.le_restrict_apply _ _
  have bd : μ.real (bad ∩ B) ≤ P := by
    apply le_of_mul_le_mul_left _ hk
    apply (mul_le_mul_of_nonneg_left bm hk.le).trans
    apply mark.trans
    unfold f
    rw [integral_add iu iv]
    exact cost
  have un := (measureReal_mono sub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  change P ≤ μ.real good
  linarith
end StefBallot
#print axioms StefBallot.rotate
#print axioms StefBallot.rotateMass
#print axioms StefBallot.retain
