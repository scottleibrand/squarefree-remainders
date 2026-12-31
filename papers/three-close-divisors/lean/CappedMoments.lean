import CappedOverlap
namespace StefGeom
open MeasureTheory Set Real Filter
open scoped ENNReal
noncomputable section

theorem quad (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ y in Icc (-t) t, density t y * (a+b*y^2)) = a+b*t^2/5 := by
  let f := fun y : ℝ => 3/(4*t)*(a*y+(b-a/t^2)*y^3/3-b/t^2*y^5/5)
  have d (y : ℝ) : HasDerivAt f (density t y * (a+b*y^2)) y := by
    have e := (((hasDerivAt_id' y).const_mul a).add
      (((hasDerivAt_pow 3 y).const_mul (b-a/t^2)).div_const 3)).sub
        (((hasDerivAt_pow 5 y).const_mul (b/t^2)).div_const 5)
    unfold f density
    convert e.const_mul (3/(4*t)) using 1; norm_num; ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -t ≤ t),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d y)
        (Continuous.intervalIntegrable (by unfold density; fun_prop) _ _)]
  unfold f
  field_simp
  ring

theorem full {t : ℝ} (ht : 0 < t) : (∫ y in Icc (-t) t, density t y) = 1 := by
  simpa using quad 1 0 ht

theorem quadraticHit {A : Set ℝ} (ha : IsCompact A) {t : ℝ} (ht : 0 < t) :
    3/4*(length A/t - moment A/t^3) ≤ ∫ y in A ∩ Icc (-t) t, density t y := by
  have i : IntegrableOn (density t) A := ContinuousOn.integrableOn_compact ha
    (show ContinuousOn (density t) A by unfold density; fun_prop)
  have ia : IntegrableOn (fun _ : ℝ => t^2) A := integrableOn_const ha.measure_lt_top.ne
  have ib : IntegrableOn (fun x : ℝ => x^2) A :=
    ContinuousOn.integrableOn_compact ha (by fun_prop)
  have eq : density t = fun y => (3/(4*t^3))*(t^2-y^2) := by
    funext y
    unfold density
    field_simp
  have e : (∫ y in A, density t y) = 3/4*(length A/t - moment A/t^3) := by
    rw [eq,integral_const_mul,integral_sub ia ib,setIntegral_const,smul_eq_mul]
    unfold length moment
    field_simp
  rw [← e,← setIntegral_indicator measurableSet_Icc]
  apply integral_mono i (i.indicator measurableSet_Icc)
  intro y
  by_cases h : y ∈ Icc (-t) t
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,eq]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  simp only [mem_Icc,not_and] at h
  by_cases p : -t ≤ y
  · nlinarith [h p]
  · nlinarith

theorem quadSpread {A B : Set ℝ} (ha : IsCompact A) (_hb : IsCompact B)
    (sub : B ⊆ A) {t : ℝ} (ht : 0 < t) :
    (∫ y in Icc (-t) t, density t y * moment (capped A B y)) ≤
      3*moment A + 2/5*t^2*length A := by
  have m (y : ℝ) : moment (capped A B y) ≤ moment (addLabel A y) := by
    have inc : capped A B y ⊆ addLabel A y := by
      intro x hx
      rcases hx with (u|u)|u
      · exact Or.inl u
      · exact Or.inr (Or.inr (by rw [add_comm]; exact sub u))
      · exact Or.inr (Or.inl (by rw [add_comm]; exact sub u))
    have c : IsCompact (addLabel A y) :=
      ha.union (((Homeomorph.addRight y).isCompact_preimage.mpr ha).union
        ((Homeomorph.addRight (-y)).isCompact_preimage.mpr ha))
    exact setIntegral_mono_set (ContinuousOn.integrableOn_compact c (by fun_prop))
      (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall inc)
  have pos (y) (hy : y ∈ Icc (-t) t) : 0 ≤ density t y := by
    unfold density
    have x := (div_le_iff₀ ht).mpr (show y ≤ 1*t by linarith [hy.2])
    have z := (le_div_iff₀ ht).mpr (show -1*t ≤ y by linarith [hy.1])
    exact mul_nonneg (by positivity) (by nlinarith)
  apply le_trans _ (le_of_eq ((quad (3*moment A) (2*length A) ht).trans (by ring)))
  apply integral_mono_of_nonneg _ (ContinuousOn.integrableOn_Icc (by unfold density; fun_prop))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    apply mul_le_mul_of_nonneg_left _ (pos y hy)
    exact (m y).trans ((spread ha y).trans_eq (by ring))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact mul_nonneg (pos y hy) (integral_nonneg (fun x => sq_nonneg x))
end
end StefGeom
#print axioms StefGeom.full
#print axioms StefGeom.quadraticHit
#print axioms StefGeom.quadSpread
