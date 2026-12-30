import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
namespace StefCouple
open Real MeasureTheory ProbabilityTheory Finset

/-- A polynomial in the new starting scale absorbs both logarithmic
losses. This avoids a separate split at sqrt L. -/
theorem rescale {u L b : ℝ} (hu : 1 ≤ u) (hl : u ≤ L) (hb : 0 ≤ b) :
    u^(1-b)*(1+log u)/(1+log (L/u))^((3:ℝ)/2) ≤
    u^4/(1+log L)^((3:ℝ)/2) := by
  have pu : 0 < u := by linarith
  have pl : 0 < L := by linarith
  have h := Real.log_nonneg ((one_le_div pu).mpr hl)
  have m := Real.log_nonneg hu
  have l := Real.log_nonneg (hu.trans hl)
  have f : 1+log L ≤ u*(1+log (L/u)) := by
    have w := Real.log_le_sub_one_of_pos pu
    rw [Real.log_div pl.ne' pu.ne'] at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) h]
  have a := Real.rpow_le_rpow (by linarith : 0 ≤ 1+log L) f (by norm_num : (0:ℝ) ≤ 3/2)
  rw [Real.mul_rpow pu.le (by linarith)] at a
  have a1 := Real.rpow_le_rpow_of_exponent_le hu (by linarith : 1-b ≤ 1)
  rw [Real.rpow_one] at a1
  have a2 := Real.rpow_le_rpow_of_exponent_le hu (by norm_num : (3:ℝ)/2 ≤ (2:ℝ))
  rw [Real.rpow_two] at a2
  have a3 : 1+log u ≤ u := by linarith [log_le_sub_one_of_pos pu]
  have p1 : 0 < 1+log (L/u) := by linarith
  have p2 : 0 < 1+log L := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have z := mul_le_mul a1 a3 (by linarith) pu.le
  apply (mul_le_mul z a (by positivity) (by positivity)).trans
  nlinarith only [mul_le_mul_of_nonneg_right a2
    (show 0 ≤ u^2*(1+log (L/u))^((3:ℝ)/2) by positivity)]

theorem charge (n : ℕ) :
    (∑ j ∈ range n, 1/((j:ℝ)+1)^2) ≤ 2 := by
  have a : ∀ k : ℕ, (∑ j ∈ range k, 1/((j:ℝ)+1)^2) ≤ 2-2/((k:ℝ)+1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ, Nat.cast_succ]
      refine (add_le_add_left ih _).trans ?_
      field_simp
      nlinarith [show 0 ≤ (k:ℝ) by positivity]
  exact (a n).trans (sub_le_self _ (by positivity))

/-- The dropped conditions after j need not be independent of the
continuous suffix. Only the bad event AT j must be independent of it. -/
theorem lastBad {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (target clean : Set Ω) (bad tail : ℕ → Set Ω)
    {D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (none : ∀ x ∈ target, (∀ j < n, x ∉ bad j) → x ∈ clean)
    (suffix : ∀ x ∈ target, ∀ j < n, (∀ i < n, j < i → x ∉ bad i) → x ∈ tail j)
    (ind : ∀ j < n, IndepSet (bad j) (tail j) μ)
    (rare : ∀ j < n, μ.real (bad j) ≤ D / ((j:ℝ)+1)^6)
    (cont : ∀ j < n, μ.real (tail j) ≤ C*((j:ℝ)+1)^4) :
    μ.real target ≤ μ.real clean + 2*D*C := by
  classical
  have sub : target ⊆ clean ∪ ⋃ j ∈ range n, bad j ∩ tail j := by
    intro x hx
    by_cases h : ∀ j < n, x ∉ bad j
    · exact Or.inl (none x hx h)
    push Not at h
    let B := (range n).filter (fun j => x ∈ bad j)
    have ne : B.Nonempty := by obtain ⟨j,hj,e⟩ := h; exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,e⟩⟩
    let j := B.max' ne
    obtain ⟨hj,hb⟩ := mem_filter.mp (B.max'_mem ne)
    apply Or.inr
    refine Set.mem_iUnion₂.mpr ⟨j,hj,hb,suffix x hx j (mem_range.mp hj) ?_⟩
    intro i hi hji ei
    exact (not_le.mpr hji) (B.le_max' i (mem_filter.mpr ⟨mem_range.mpr hi,ei⟩))
  apply (measureReal_mono sub).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add_right
  apply (measureReal_biUnion_finset_le _ _).trans
  have bound := mul_le_mul_of_nonneg_left (charge n) (show 0 ≤ D*C by positivity)
  rw [mul_sum] at bound
  apply le_trans _ (bound.trans (le_of_eq (by ring)))
  apply sum_le_sum
  intro j hj
  have h := mem_range.mp hj
  rw [Measure.real,(ind j h).measure_inter_eq_mul,ENNReal.toReal_mul]
  apply (mul_le_mul (rare j h) (cont j h) measureReal_nonneg (by positivity)).trans
  exact le_of_eq (by field_simp)
end StefCouple
#print axioms StefCouple.rescale
#print axioms StefCouple.charge
#print axioms StefCouple.lastBad
