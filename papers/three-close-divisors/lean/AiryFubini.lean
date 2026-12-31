import AirySmoothMean

/-! Adjoint identity for possibly unbounded nonnegative payoffs. Finiteness
on the smoothed side proves integrability of the original pairing. -/
noncomputable section
open Real Set MeasureTheory
namespace AiryODE.Smoothing
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ρ : Measure ℝ} [IsLocallyFiniteMeasure ρ]
  {Z : Ω → ℝ} {f g : ℝ → ℝ} {d : ℝ}

theorem transpose (mz : Measurable Z)
    (pres : ∀ z, MeasurePreserving (fun x => x + Z z) ρ ρ)
    (mf : Measurable f) (mg : Measurable g) (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x)
    (ix : ∀ y, Integrable (fun z => cut f (y-Z z)) μ)
    (ip : Integrable (fun y => pull μ Z d f y * g y) ρ) :
    Integrable (fun x => f x * kernel μ Z d g x) ρ ∧
      (∫ x, f x * kernel μ Z d g x ∂ρ) = ∫ y, pull μ Z d f y * g y ∂ρ := by
  let U := fun q : Ω × ℝ => cut f (q.2-Z q.1) * arrival d g q.2
  let L := fun q : Ω × ℝ => (q.1,q.2+Z q.1)
  have ml : MeasurePreserving L (μ.prod ρ) (μ.prod ρ) :=
    (MeasurePreserving.id μ).skew_product (g := fun z y => y+Z z)
      (measurable_snd.add (mz.comp measurable_fst))
      (Filter.Eventually.of_forall fun z => (pres z).map_eq)
  have m : Measurable U := ((mf.indicator measurableSet_Ici).comp
    (measurable_snd.sub (mz.comp measurable_fst))).mul
    ((arrival_meas _ mg).comp measurable_snd)
  have nu (q : Ω × ℝ) : ‖U q‖ = U q := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (cut_nn nf _) (arrival_nn _ ng _))]
  have e (y : ℝ) : (∫ z, U (z,y) ∂μ) = pull μ Z d f y * g y := by
    simp only [U,pull,arrival]
    rw [integral_mul_const]
    rcases le_or_gt 0 y with h|h
    · rw [cut_right h,cut_right h]
      ring
    · simp [h]
  have i : Integrable U (μ.prod ρ) := by
    rw [integrable_prod_iff' m.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun y => (ix y).mul_const (arrival d g y),?_⟩
    simp_rw [nu,e]
    exact ip
  have j := ml.integrable_comp_of_integrable i
  have v (x : ℝ) : (∫ z, (U ∘ L) (z,x) ∂μ) = f x * kernel μ Z d g x := by
    simp only [Function.comp_apply,L,U,add_sub_cancel_right,integral_const_mul,kernel]
    rcases le_or_gt 0 x with h|h <;> simp [h]
  have r := j.integral_prod_right
  simp_rw [v] at r
  refine ⟨r,?_⟩
  have a : (∫ q, (U ∘ L) q ∂μ.prod ρ) = ∫ q, U q ∂μ.prod ρ := change_measure ml m
  rw [integral_prod_symm _ j,integral_prod_symm _ i] at a
  simp_rw [v,e] at a
  exact a

#print axioms transpose
end AiryODE.Smoothing
