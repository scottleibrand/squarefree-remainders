import Cylinders

/-! Recurrence without constructing a measure on infinite paths.
The set of trees from which a target can still be reached is closed
under going to the parent. Stationarity makes the reverse implication
true almost surely for both possible children. -/
namespace Ties.Link
open MeasureTheory Filter Finset Rigidity
open scoped Classical
noncomputable section
variable {A : Set PriceSpace} {x : PriceSpace}

def reachable (A : Set PriceSpace) : Set PriceSpace :=
  {x | ∃ w, view w x ∈ A}

lemma reach_measurable (e : MeasurableSet A) : MeasurableSet (reachable A) := by
  unfold reachable
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion (fun i => e.preimage (view_continuous i).measurable)

lemma reach_up {i} (e : priceChild i x ∈ reachable A) : x ∈ reachable A := by
  obtain ⟨w,h⟩ := e
  exact ⟨i::w,by rwa [view_head]⟩

def flag (A : Set PriceSpace) : PriceSpace → ℝ := A.indicator (fun _ => (1:ℝ))

lemma flag_meas (h : MeasurableSet A) : Measurable (flag A) :=
  measurable_const.indicator h

lemma flag_unit (A : Set PriceSpace) (x) : flag A x ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : x ∈ A <;> simp [flag,h]

lemma flag_norm (A : Set PriceSpace) (x) : ‖flag A x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (flag_unit A x).1]
  exact (flag_unit A x).2

lemma reach_compare (A : Set PriceSpace) (x : PriceSpace) (i) :
    flag (reachable A) (priceChild i x) ≤ flag (reachable A) x := by
  by_cases h : priceChild i x ∈ reachable A
  · simp [flag,h,reach_up h]
  rw [flag,Set.indicator_of_notMem h]
  exact (flag_unit _ _).1

theorem returns (P : Law) (h : P.ratio priceRatio = blockExponent)
    (e : MeasurableSet A) :
    ∀ᵐ x ∂P.ν, x ∈ A → ∀ i, ∃ w, view (i::w) x ∈ A := by
  let f := flag (reachable A)
  have m := flag_meas (reach_measurable e)
  have b := flag_norm (reachable A)
  have u (x : PriceSpace) (i) (_ : i ∈ (univ : Finset Bool)) :
      P.q i x * f (priceChild i x) ≤ P.q i x * f x :=
    mul_le_mul_of_nonneg_left (reach_compare _ _ _) (P.nonneg i x)
  have s (x) : ∑ i, P.q i x * f x = f x := by rw [←sum_mul,P.total,one_mul]
  have y : 0 ≤ fun x => f x - advance P f x :=
    fun x => sub_nonneg.mpr ((sum_le_sum (u x)).trans_eq (s x))
  have t := integrable_test m b P.ν
  have k := advance_integrable P m b
  have r : (fun x => f x - advance P f x) =ᵐ[P.ν] 0 := by
    apply (integral_eq_zero_iff_of_nonneg y (t.sub k)).mp
    rw [integral_sub t k,advance_eq P m b,sub_self]
  filter_upwards [r,transitions P h] with x a l t i
  have eq : advance P f x = f x := (sub_eq_zero.mp a).symm
  have same := (sum_eq_sum_iff_of_le (u x)).mp (eq.trans (s x).symm) i (mem_univ _)
  have pos : 0 < P.q i x := (l i).symm ▸ predicted_pos _ _
  have g := mul_left_cancel₀ pos.ne' same
  have root : x ∈ reachable A := ⟨[],t⟩
  have j : priceChild i x ∈ reachable A := by
    by_contra ne
    simp [f,flag,ne,root] at g
  obtain ⟨w,z⟩ := j
  exact ⟨w,by rwa [view_head]⟩

#print axioms Ties.Link.returns
end
end Ties.Link
