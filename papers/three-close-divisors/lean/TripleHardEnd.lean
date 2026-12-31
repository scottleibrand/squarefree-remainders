import TripleSmooth
namespace TripleCount.Occupation
open Real Set MeasureTheory
noncomputable section

/-- From a smooth terminal visit inequality to any distant endpoint band
with arbitrary nonnegative reweighting. Constants do not depend on the band. -/
theorem hardEnd {a b M : ℝ} (pa : 0 < a) (pb : 0 < b) (pm : 0 ≤ M)
    {f g : ℝ → ℝ} (pf : ∀ x, 0 ≤ x → 0 ≤ f x) (pg : ∀ x, 0 ≤ x → 0 ≤ g x)
    (shape : decreasing (tangentWeight a) f) (dec : decreasing f g)
    (fi : IntegrableOn (tilt (a+2*b) f) (Ici (0:ℝ)))
    (gi : IntegrableOn (tilt (a+2*b) g) (Ici (0:ℝ)))
    (init : 0 < ∫ x in Icc (0:ℝ) 1, tilt (a+2*b) f x)
    (bound : (∫ x in Ici (0:ℝ), tilt (a+2*b) g x) ≤
      M * (∫ x in Ici (0:ℝ), tilt (a+2*b) f x))
    {B : Set ℝ} (mb : MeasurableSet B) (high : B ⊆ Ici 1)
    (w : ℝ → ℝ) (pw : ∀ y ∈ B, 0 ≤ w y)
    (fw : IntegrableOn (fun y => f y * w y) B)
    (gw : IntegrableOn (fun y => g y * w y) B) :
    (∫ y in B, g y * w y) ≤ M * inflation a b * (∫ y in B, f y * w y) := by
  have c := compare measurableSet_Icc mb (fi.mono_set Icc_subset_Ici_self)
    (gi.mono_set Icc_subset_Ici_self) fw gw (by
      intro x hx y hy
      have q := dec x y hx.1 (hx.2.trans (high hy))
      unfold tilt
      linarith only [mul_le_mul_of_nonneg_right q
        (mul_nonneg (pw y hy) (exp_pos (-((a+2*b)*x))).le)])
  have k : (∫ x in Icc (0:ℝ) 1, tilt (a+2*b) g x) ≤
      M * ((∫ x in Icc (0:ℝ) 1, tilt (a+2*b) f x) * inflation a b) := by
    refine le_trans ?_ (bound.trans (mul_le_mul_of_nonneg_left (smoothMass pa pb pf shape fi) pm))
    refine setIntegral_mono_set gi ?_ Icc_subset_Ici_self.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact mul_nonneg (pg x hx) (exp_pos _).le
  have pos : 0 ≤ ∫ y in B, f y * w y := setIntegral_nonneg mb
    fun y hy => mul_nonneg (pf y (le_trans zero_le_one (high hy))) (pw y hy)
  apply le_of_mul_le_mul_right _ init
  exact c.trans ((mul_le_mul_of_nonneg_right k pos).trans_eq (by ring))

end
end TripleCount.Occupation
#print axioms TripleCount.Occupation.hardEnd
