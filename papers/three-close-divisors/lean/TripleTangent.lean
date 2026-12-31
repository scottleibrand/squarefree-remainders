import TripleHardEnd
namespace TripleCount.Occupation
open Real Set MeasureTheory
noncomputable section
variable {a d : ℝ} {f : ℝ → ℝ}

lemma aheadCont (c : Continuous f) (d : ℝ) : Continuous (ahead d f) := by
  have prim : Continuous (fun u => ∫ s in (0:ℝ)..u, f s) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).continuousAt
  have eq : ahead d f = (fun u => ∫ s in (0:ℝ)..u, f s) ∘
      (fun x => max 0 (x+d)) := by
    ext x
    simp only [Function.comp_apply,ahead]
    rcases le_total 0 (x+d) with h|h
    · rw [max_eq_right h,intervalIntegral.integral_of_le h,integral_Icc_eq_integral_Ioc]
    · rw [max_eq_left h,intervalIntegral.integral_same,integral_Icc_eq_integral_Ioc,
        Ioc_eq_empty (not_lt.mpr h),setIntegral_empty]
  rw [eq]
  exact prim.comp (by fun_prop)

lemma tangentStep (pa : 0 < a) (hd : 1 ≤ a*d) :
    decreasing (tangentWeight a) (ahead d (tangentWeight a)) := by
  have pd : 0 < d := by by_contra! neg;nlinarith
  have eq (x : ℝ) (px : 0 ≤ x) :
      ahead d (tangentWeight a) x = (x+d)*exp (a*x)*exp (a*d) := by
    have e : (∫ y in (0:ℝ)..x+d, tangentWeight a y) =
        (x+d)*exp (a*(x+d)) - 0*exp (a*0) := by
      have c : Continuous (tangentWeight a) := by unfold tangentWeight;fun_prop
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => t*exp (a*t))
        ?_ (c.intervalIntegrable _ _)
      intro t _
      convert (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_mul a).exp using 1
      unfold tangentWeight
      ring
    rw [ahead,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith),
      e,zero_mul,sub_zero,mul_add,exp_add,mul_assoc]
  intro x y hx xy
  rw [eq y (hx.trans xy),eq x hx]
  have c : (y+d)*(1+a*x) ≤ (x+d)*(1+a*y) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr xy)]
  unfold tangentWeight
  linarith only [mul_le_mul_of_nonneg_right c
    (show 0 ≤ exp (a*x)*exp (a*y)*exp (a*d) by positivity)]

lemma preserveShape (pa : 0 < a) (hd : 1 ≤ a*d)
    (cf : Continuous f) (pf : ∀ x, 0 ≤ x → 0 ≤ f x)
    (shape : decreasing (tangentWeight a) f) :
    decreasing (tangentWeight a) (ahead d f) := by
  have pd : 0 < d := by by_contra! neg;nlinarith
  have ct : Continuous (tangentWeight a) := by unfold tangentWeight;fun_prop
  intro x y hx xy
  have pos : 0 < ahead d (tangentWeight a) x := by
    have px : 0 < x+d := by linarith
    have p (z) (hz : 0 ≤ z) : 0 < tangentWeight a z := by unfold tangentWeight;positivity
    rw [ahead,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le px.le]
    exact intervalIntegral.integral_pos px ct.continuousOn
      (fun z hz => (p z hz.1.le).le) ⟨0,⟨le_rfl,px.le⟩,p 0 le_rfl⟩
  have m := forward ct cf shape d x y hx xy
  have u := tangentStep pa hd x y hx xy
  have h : 0 ≤ ahead d f x := setIntegral_nonneg measurableSet_Icc fun z hz => pf z hz.1
  apply le_of_mul_le_mul_right _ pos
  linarith only [mul_le_mul_of_nonneg_right m (show 0 ≤ tangentWeight a x by
    unfold tangentWeight;positivity),mul_le_mul_of_nonneg_left u h]

end
end TripleCount.Occupation
#print axioms TripleCount.Occupation.preserveShape
