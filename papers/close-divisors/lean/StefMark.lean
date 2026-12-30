import StefZone
namespace StefPrime.Compare
open Real MeasureTheory StefGeom StefOrder Filter Topology
noncomputable section
variable {Z : Set ℝ} {t : ℝ}

lemma measAdd (hz : MeasurableSet Z) :
    MeasurableSet {p : ℝ × ℝ | p.2 ∈ addLabel Z p.1} :=
  (hz.preimage measurable_snd).union
    ((hz.preimage (measurable_snd.add measurable_fst)).union
      (hz.preimage (measurable_snd.add measurable_fst.neg)))

lemma measInt (hz : MeasurableSet Z) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun x => ∫ y in addLabel Z x, f y) := by
  have k : Measurable (Function.uncurry (fun x => (addLabel Z x).indicator f)) := by
    convert (hf.comp measurable_snd).indicator (measAdd hz) using 1
    ext p
    by_cases h : p.2 ∈ addLabel Z p.1 <;> simp [Function.uncurry,Set.indicator,h]
  have m := (k.stronglyMeasurable.integral_prod_right (ν:=volume)).measurable
  simp_rw [integral_indicator (measurableAdd hz _)] at m
  exact m

lemma measRatio (hz : MeasurableSet Z) : Measurable (ratio Z) := by
  have h := measInt hz (measurable_const (a:=(1:ℝ)))
  simp only [setIntegral_const,smul_eq_mul,mul_one] at h
  exact h.div_const _

lemma measNext (hz : MeasurableSet Z) (t : ℝ) : Measurable (nextM Z t) :=
  (measInt hz (f:=fun y => y^2) (by fun_prop)).div_const _

lemma intLoss (hz : IsCompact Z) (hw : 0 < length Z) (ht : 0 < t) :
    Integrable (fun x => 3 - ratio Z x) (law t) := by
  have : IsProbabilityMeasure (law t) := prob ht
  refine (integrable_const (2:ℝ)).mono'
    (measurable_const.sub (measRatio hz.measurableSet)).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  obtain ⟨l,u⟩ := ratioRange hz hw x
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr u)]
  linarith

lemma nextNN (Z : Set ℝ) (ht : 0 < t) (x : ℝ) : 0 ≤ nextM Z t x :=
  div_nonneg (integral_nonneg fun y => sq_nonneg y) (by positivity)

lemma intNext (hz : IsCompact Z) (ht : 0 < t) : Integrable (nextM Z t) (law t) := by
  have : IsProbabilityMeasure (law t) := prob ht
  have mem : ∀ᵐ x ∂law t, x ∈ Set.Icc (-t) t :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  apply (integrable_const ((3*moment Z+2*t^2*length Z)/t^3)).mono'
    (measNext hz.measurableSet _).aestronglyMeasurable
  filter_upwards [mem] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (nextNN Z ht x)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (spread hz x).trans
  have e : x^2 ≤ t^2 := sq_le_sq' hx.1 hx.2
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [e]) measureReal_nonneg)

def jumpFactor (Z : Set ℝ) (r : ℝ → ℝ) (x : ℝ) :=
  (1-dead Z x) * exp (-a0*log (ratio Z x)) * r x
def jumped (Z : Set ℝ) (t : ℝ) (r : ℝ → ℝ) (x : ℝ) :=
  jumpFactor Z r x * (1+2/5*nextM Z t x)

lemma jumpBounds (hz : IsCompact Z) (hw : 0 < length Z)
    {r : ℝ → ℝ} (r0 : ∀ x, 0 ≤ r x)
    (ru : ∀ x, r x ≤ exp (2/1000*(log 3 - log (ratio Z x)))) (x : ℝ) :
    0 ≤ jumpFactor Z r x ∧ ‖jumpFactor Z r x‖ ≤ Q0 := by
  have a : 0 < a0 := by unfold a0;exact div_pos (log_pos gpos) (zero_lt_one.trans gpos)
  have l := log_nonneg (ratioRange hz hw x).1
  have e : exp (-a0*log (ratio Z x)) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) l)
  have k : r x ≤ Q0 := (ru x).trans (exp_le_exp.mpr (by linarith))
  have o : 0 ≤ r x := r0 _
  by_cases m : x ∈ Z
  · simp [jumpFactor,dead,m,Q0,(exp_pos _).le]
  simp only [jumpFactor,dead,Set.indicator_of_notMem m,sub_zero,one_mul]
  have u := mul_nonneg (exp_pos (-a0*log (ratio Z x))).le o
  rw [Real.norm_eq_abs,abs_of_nonneg u]
  exact ⟨u,(mul_le_of_le_one_left o e).trans k⟩

lemma intJumps (hz : IsCompact Z) (hw : 0 < length Z) (ht : 0 < t)
    {r : ℝ → ℝ} (rm : Measurable r) (r0 : ∀ x, 0 ≤ r x)
    (ru : ∀ x, r x ≤ exp (2/1000*(log 3 - log (ratio Z x)))) :
    Integrable (jumpFactor Z r) (law t) ∧ Integrable (jumped Z t r) (law t) := by
  have : IsProbabilityMeasure (law t) := prob ht
  have d : Measurable (dead Z) := measurable_const.indicator hz.measurableSet
  have j : Measurable (jumpFactor Z r) :=
    ((measurable_const.sub d).mul
      (measurable_const.mul (measRatio hz.measurableSet).log).exp).mul rm
  have h : ∀ᵐ x ∂law t, ‖jumpFactor Z r x‖ ≤ Q0 :=
    Eventually.of_forall fun x => (jumpBounds hz hw r0 ru x).2
  exact ⟨(integrable_const Q0).mono' j.aestronglyMeasurable h,
    ((integrable_const (1:ℝ)).add ((intNext hz ht).const_mul (2/5:ℝ))).bdd_mul
      j.aestronglyMeasurable h⟩

end
end StefPrime.Compare
#print axioms StefPrime.Compare.intLoss
#print axioms StefPrime.Compare.intNext
#print axioms StefPrime.Compare.intJumps
