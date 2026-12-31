import StefGeometry
namespace StefGeom
open MeasureTheory Set Real Filter

def addLabel (Z : Set ℝ) (y : ℝ) : Set ℝ := {x | x ∈ Z ∨ x+y ∈ Z ∨ x+(-y) ∈ Z}

theorem measurableAdd {Z : Set ℝ} (hz : MeasurableSet Z) (y : ℝ) :
    MeasurableSet (addLabel Z y) :=
  hz.union ((hz.preimage (measurable_id.add measurable_const)).union
    (hz.preimage (measurable_id.add measurable_const)))

noncomputable def part (Z : Set ℝ) (y x : ℝ) :=
  Z.indicator (fun u => (u-y)^2) (x+y)

theorem partInt {Z : Set ℝ} (hz : IsCompact Z) (y : ℝ) :
    Integrable (part Z y) := by
  have h : Integrable (Z.indicator (fun u => (u-y)^2)) :=
    (integrable_indicator_iff hz.measurableSet).mpr (ContinuousOn.integrableOn_compact hz (by fun_prop))
  exact ((measurePreserving_add_right volume y).integrable_comp h.aestronglyMeasurable).mpr h

theorem partEq {Z : Set ℝ} (hz : IsCompact Z) (y : ℝ) :
    (∫ x, part Z y x) = ∫ u in Z, (u-y)^2 := by
  unfold part
  rw [(measurePreserving_add_right volume y).integral_comp
    (MeasurableEquiv.addRight y).measurableEmbedding, integral_indicator hz.measurableSet]

theorem spread {Z : Set ℝ} (hz : IsCompact Z) (y : ℝ) :
    moment (addLabel Z y) ≤ 3*moment Z + 2*y^2*length Z := by
  have maj (x : ℝ) : (addLabel Z y).indicator (fun u => u^2) x ≤
      part Z 0 x + part Z y x + part Z (-y) x := by
    unfold part
    by_cases h1 : x ∈ Z <;> by_cases h2 : x+y ∈ Z <;> by_cases h3 : x+(-y) ∈ Z <;>
      simp [addLabel,indicator,h1,h2,h3] <;> nlinarith [sq_nonneg x]
  have h := integral_mono_of_nonneg (μ:=volume)
    (Eventually.of_forall (fun x => show 0 ≤ (addLabel Z y).indicator (fun u => u^2) x by
      unfold indicator; split <;> positivity))
    (((partInt hz 0).add (partInt hz y)).add (partInt hz (-y))) (Eventually.of_forall maj)
  simp only [Pi.add_apply] at h
  have i : Integrable (fun x => part Z 0 x + part Z y x) := (partInt hz 0).add (partInt hz y)
  rw [integral_indicator (measurableAdd hz.measurableSet y),integral_add i (partInt hz (-y)),
      integral_add (partInt hz 0) (partInt hz y),partEq hz,partEq hz,partEq hz] at h
  have ia (z : ℝ) : IntegrableOn (fun u => (u-z)^2) Z :=
    ContinuousOn.integrableOn_compact hz (by fun_prop)
  have ib : IntegrableOn (fun u => (u-0)^2 + (u-y)^2) Z := (ia 0).add (ia y)
  rw [← integral_add (ia 0) (ia y), ← integral_add ib (ia (-y))] at h
  have f : (fun u : ℝ => (u-0)^2 + (u-y)^2 + (u- -y)^2) =
      (fun u => 3*u^2+2*y^2) := by funext; ring
  have ic : IntegrableOn (fun u : ℝ => 3*u^2) Z :=
    ContinuousOn.integrableOn_compact hz (by fun_prop)
  have idd : IntegrableOn (fun _ : ℝ => 2*y^2) Z :=
    ContinuousOn.integrableOn_compact hz (by fun_prop)
  rw [f,integral_add ic idd, integral_const_mul,setIntegral_const,smul_eq_mul,mul_comm (volume.real Z)] at h
  exact h

theorem meanSpread {Z : Set ℝ} (hz : IsCompact Z) {t : ℝ} (ht : 0 < t) :
    (∫ y in Icc (-t) t, moment (addLabel Z y)) / (2*t) ≤
      3*moment Z + 2/3*t^2*length Z := by
  have ia : IntegrableOn (fun _ : ℝ => 3*moment Z) (Icc (-t) t) :=
    continuousOn_const.integrableOn_Icc
  have ib : IntegrableOn (fun y : ℝ => 2*y^2*length Z) (Icc (-t) t) :=
    ContinuousOn.integrableOn_Icc (by fun_prop)
  have h := integral_mono_of_nonneg
    (Eventually.of_forall (fun y => show 0 ≤ moment (addLabel Z y) from
      integral_nonneg (fun u => sq_nonneg u)))
    (ia.add ib) (Eventually.of_forall (spread hz))
  simp only [Pi.add_apply] at h
  rw [integral_add ia ib,setIntegral_const,smul_eq_mul,volume_real_Icc,
      max_eq_left (by linarith),integral_mul_const,integral_const_mul] at h
  have hc := centered t ht.le
  unfold moment at hc
  rw [hc] at h
  rw [div_le_iff₀ (by positivity : 0 < 2*t)]
  linarith
end StefGeom
#print axioms StefGeom.spread
#print axioms StefGeom.meanSpread
