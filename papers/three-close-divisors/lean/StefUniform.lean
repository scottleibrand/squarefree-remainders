import StefOverlap
import StefCompare
namespace StefGeom
open MeasureTheory Set Real StefOrder
open scoped ENNReal

noncomputable def law (t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (2*t)⁻¹ • volume.restrict (Icc (-t) t)

theorem prob {t : ℝ} (ht : 0 < t) : IsProbabilityMeasure (law t) := by
  constructor
  unfold law
  rw [Measure.smul_apply, smul_eq_mul,Measure.restrict_apply_univ, volume_Icc,
    show t - -t = 2*t by ring, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (by positivity : 2*t ≠ 0), ENNReal.ofReal_one]

theorem avg {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) :
    (∫ x, f x ∂law t) = (∫ x in Icc (-t) t, f x)/(2*t) := by
  unfold law
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity), smul_eq_mul,div_eq_mul_inv,mul_comm]

noncomputable def ratio (Z : Set ℝ) (x : ℝ) := length (addLabel Z x)/length Z
noncomputable def nextM (Z : Set ℝ) (t x : ℝ) := moment (addLabel Z x)/t^3
noncomputable def dead (Z : Set ℝ) := Z.indicator (fun _ => (1:ℝ))

theorem ratioRange {Z : Set ℝ} (hz : IsCompact Z) (hw : 0 < length Z) (x : ℝ) :
    1 ≤ ratio Z x ∧ ratio Z x ≤ 3 := by
  have e : addLabel Z x = Z ∪ (sh Z x ∪ sh Z (-x)) := by
    ext y; simp [addLabel,sh,add_comm]
  have f : volume (addLabel Z x) ≠ ⊤ := by
    rw [e]
    apply (measure_union_lt_top hz.measure_lt_top _).ne
    apply measure_union_lt_top <;> rw [shVol hz.measurableSet] <;> exact hz.measure_lt_top
  unfold ratio
  rw [one_le_div hw,div_le_iff₀ hw]
  exact ⟨measureReal_mono (fun _ hy => Or.inl hy) f,
    sub_nonneg.mp (loss hz.measurableSet hz.measure_lt_top.ne x).1⟩

theorem normalizedHit {Z : Set ℝ} (hz : IsCompact Z) {t : ℝ} (ht : 0 < t) :
    length Z/t - moment Z/t^3 ≤ 2*(∫ x, dead Z x ∂law t) := by
  rw [avg ht, dead,setIntegral_indicator hz.measurableSet, setIntegral_const, smul_eq_mul,
    mul_one, inter_comm]
  exact hit hz.measurableSet hz.measure_lt_top.ne
    (ContinuousOn.integrableOn_compact hz (by fun_prop)) t ht

theorem normalizedSpread {Z : Set ℝ} (hz : IsCompact Z) {t : ℝ} (ht : 0 < t) :
    (∫ x, nextM Z t x ∂law t) ≤ 3*(moment Z/t^3)+2/3*(length Z/t) := by
  rw [avg ht]
  unfold nextM
  rw [integral_div,div_right_comm]
  apply (div_le_div_of_nonneg_right (meanSpread hz ht) (by positivity : 0 ≤ t^3)).trans
  exact le_of_eq (by field_simp)

theorem normalizedLoss {Z : Set ℝ} (hz : IsCompact Z) (hw : 0 < length Z)
    {t : ℝ} (ht : 0 < t) :
    (∫ x, 3-ratio Z x ∂law t) ≤ 5/4*(length Z/t) := by
  rw [avg ht]
  exact avgLoss hz.measurableSet hz.measure_lt_top.ne ht hw
end StefGeom

namespace StefGeom
open MeasureTheory Set Real StefOrder Filter Topology

/-- Instantiate the analytic segment on the actual union of translates,
with a signed uniform mark. Remaining hypotheses describe the soft test,
integrability and the first-arrival integral. -/
noncomputable def segment {Z : Set ℝ} (hz : IsCompact Z) (hw : 0 < length Z)
    {t : ℝ} (ht : 0 < t) (w n z I : ℝ → ℝ) (p : ℝ)
    (ws : ∀ x, w x ≤ exp (2/1000*(log 3-log (ratio Z x))))
    (wn : ∀ x, 0 ≤ w x)
    (il : Integrable (fun x => 3-ratio Z x) (law t))
    (im : Integrable (nextM Z t) (law t))
    (iv : Integrable (fun x => (1-dead Z x)*exp (-a0*log (ratio Z x))*w x) (law t))
    (p1 : 1 ≤ p*Q0) (p2 : p ≤ Q0)
    (hzz : Tendsto z (𝓝[>] 0) (𝓝 1))
    (hj : Tendsto (fun u => I u/u) (𝓝[>] 0)
      (𝓝 (∫ x, (1-dead Z x)*exp (-a0*log (ratio Z x))*w x*(1+2/5*nextM Z t x) ∂law t)))
    (pieces : ∀ᶠ u in 𝓝[>] 0, exp (-((if 1 ≤ length Z/t then (1:ℝ)/1000 else 0)*u))*n u +
      b0*u*exp (-(1/1000*u))*z u ≤ p) : Segment ℝ (law t) := by
  have : IsProbabilityMeasure (law t) := prob ht
  exact {
    r := ratio Z, h := dead Z, m := nextM Z t, w := w
    U := length Z/t, V := moment Z/t^3, p := p, n := n, z := z, I := I
    hu := by positivity
    hv := div_nonneg (integral_nonneg fun x => sq_nonneg x) (by positivity)
    lo := fun x => (ratioRange hz hw x).1
    hi := fun x => (ratioRange hz hw x).2
    kill := fun x => by by_cases hx : x ∈ Z <;> simp [dead,hx]
    hw := ws, wn := wn
    mn := fun x => div_nonneg (integral_nonneg fun y => sq_nonneg y) (by positivity)
    il := il
    ih := (integrable_const _).indicator hz.measurableSet
    im := im, iv := iv
    loss := normalizedLoss hz hw ht
    mom := normalizedSpread hz ht
    hit := normalizedHit hz ht
    p1 := p1, p2 := p2, hz := hzz, hj := hj, pieces := pieces
  }

/-- A different signed uniform law may be used at every point of the flow. -/
theorem varyingScale {J : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hc : ContinuousOn J (Icc 0 s))
    (model : ∀ x ∈ Ico 0 s, ∃ (t : ℝ) (D : Segment ℝ (law t)) (k : ℝ),
      0 < t ∧ 0 < k ∧ ∀ᶠ u in 𝓝[>] 0, J (x+u)-J x = k*(D.B u-D.B 0)) :
    J s ≤ J 0 := by
  apply integrateLocal hs hc
  intro x hx
  obtain ⟨t,D,k,ht,hk,h⟩ := model x hx
  have : IsProbabilityMeasure (law t) := prob ht
  exact ⟨D.B,k,hk,h,D.slopeBound⟩
end StefGeom
#print axioms StefGeom.prob
#print axioms StefGeom.ratioRange
#print axioms StefGeom.normalizedHit
#print axioms StefGeom.normalizedSpread
#print axioms StefGeom.normalizedLoss
#print axioms StefGeom.segment
#print axioms StefGeom.varyingScale
