import AiryStop
namespace AiryClock
open MeasureTheory Real Finset
/-- Absorb the two energy losses by an affine bound. This needs neither
independence of selection and energy nor a fractional-moment transfer. -/
theorem affine (M y : ℝ) (hy : 0 ≤ y) :
    exp (-3*M/8) * y ^ (1/8:ℝ) ≤ exp (-M/8)*(1+exp (-2*M)*y) := by
  have h : ∀ z : ℝ, 0 ≤ z → z ^ (1/8:ℝ) ≤ 1+z := by
    intro z hz
    rcases le_total z 1 with h|h
    · linarith [Real.rpow_le_one hz h (by norm_num : (0:ℝ) ≤ 1/8)]
    · have w := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1:ℝ)/8 ≤ 1)
      rw [Real.rpow_one] at w
      linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (h _ (mul_nonneg (exp_pos _).le hy)) (exp_pos _).le)
  rw [Real.mul_rpow (exp_pos _).le hy,← Real.exp_mul,← mul_assoc,← exp_add]
  exact le_of_eq (by ring_nf)

/-- Fix the arrival times. Integrate over the old marks only. The function
p is the conditional selection probability, Y the discounted word energy,
and R bounds the probability of suffix failure given that word. -/
theorem select_bound {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : Finset ι) (p Y R : ι → Ω → ℝ) (M K cap D : ℝ)
    (hk : 0 ≤ K) (hc : 0 ≤ cap)
    (hp : ∀ i ∈ S, ∀ x, 0 ≤ p i x ∧ p i x ≤ cap)
    (sumP : ∀ x, ∑ i ∈ S, p i x ≤ 1)
    (hy : ∀ i ∈ S, ∀ x, 0 ≤ Y i x)
    (mean : ∀ i ∈ S, (∫ x, Y i x ∂μ) ≤ D)
    (future : ∀ i ∈ S, ∀ x, R i x ≤ K * (exp (-3*M/8) * Y i x ^ (1/8:ℝ)))
    (intY : ∀ i ∈ S, Integrable (Y i) μ)
    (intR : Integrable (fun x => ∑ i ∈ S, p i x * R i x) μ) :
    (∫ x, ∑ i ∈ S, p i x * R i x ∂μ) ≤
      K * exp (-M/8) * (1+exp (-2*M)*cap*(S.card*D)) := by
  let F := fun x => ∑ i ∈ S, Y i x
  have iF : Integrable F μ := integrable_finsetSum _ intY
  have eF : (∫ x, F x ∂μ) ≤ S.card*D := by
    unfold F
    rw [integral_finsetSum _ intY]
    simpa using (sum_le_sum mean)
  have h (x : Ω) : ∑ i ∈ S, p i x * R i x ≤
      K * exp (-M/8) * (1+exp (-2*M)*cap*F x) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (sumP x)
      (le_refl (exp (-2*M)*cap*F x))) (mul_nonneg hk (exp_pos _).le))
    unfold F
    rw [mul_sum,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i hi
    have a := (future i hi x).trans (mul_le_mul_of_nonneg_left (affine M _ (hy i hi x)) hk)
    apply (mul_le_mul_of_nonneg_left a (hp i hi x).1).trans
    have b := mul_le_mul_of_nonneg_right (hp i hi x).2
      (show 0 ≤ K * exp (-M/8) * exp (-2*M) * Y i x from
        mul_nonneg (mul_nonneg (mul_nonneg hk (exp_pos _).le) (exp_pos _).le) (hy i hi x))
    linarith only [b]
  have z := integral_mono intR (((integrable_const (1:ℝ)).add
    (iF.const_mul (exp (-2*M)*cap))).const_mul (K*exp (-M/8))) h
  simp only [Pi.add_apply] at z
  rw [integral_const_mul,integral_add (integrable_const _) (iF.const_mul _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at z
  exact z.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left eF (mul_nonneg (exp_pos _).le hc))) (mul_nonneg hk (exp_pos _).le))
end AiryClock
#print axioms AiryClock.select_bound
