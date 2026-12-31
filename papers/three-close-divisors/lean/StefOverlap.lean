import StefSpread
import Translates
namespace StefGeom
open MeasureTheory Set Real Filter
open scoped ENNReal

def sh (Z : Set ℝ) (y : ℝ) := (fun x => y+x) ⁻¹' Z
noncomputable def J (Z : Set ℝ) (y : ℝ) := length (Z ∩ sh Z y)

theorem shMeas {Z : Set ℝ} (h : MeasurableSet Z) (y : ℝ) : MeasurableSet (sh Z y) :=
  h.preimage (measurable_const.add measurable_id)

theorem shVol {Z : Set ℝ} (h : MeasurableSet Z) (y : ℝ) :
    volume (sh Z y) = volume Z :=
  (measurePreserving_add_left volume y).measure_preimage h.nullMeasurableSet

theorem pair {Z : Set ℝ} (h : MeasurableSet Z) (a b : ℝ) :
    volume.real (sh Z a ∩ sh Z b) = J Z (b-a) := by
  have e : sh Z a ∩ sh Z b = sh (Z ∩ sh Z (b-a)) a := by
    ext x
    simp [sh,sub_add_cancel,← add_assoc]
  rw [e]
  unfold J length Measure.real
  rw [shVol (h.inter (shMeas h _))]

theorem loss {Z : Set ℝ} (h : MeasurableSet Z) (fin : volume Z ≠ ⊤) (y : ℝ) :
    0 ≤ 3*length Z - length (addLabel Z y) ∧
    3*length Z - length (addLabel Z y) ≤ 2*J Z y + J Z (2*y) := by
  have f (a : ℝ) : volume (sh Z a) ≠ ⊤ := by rw [shVol h];exact fin
  have l (a : ℝ) : volume.real (sh Z a) = length Z := by
    unfold Measure.real length;rw [shVol h];rfl
  have e : addLabel Z y = (sh Z (-y) ∪ sh Z 0) ∪ sh Z y := by
    ext x
    simp [addLabel,sh,add_comm]
    tauto
  rw [e]
  have t := measureReal_union_add_inter₀ (shMeas h 0).nullMeasurableSet (f (-y)) (f 0)
  have u := measureReal_union_add_inter₀ (shMeas h y).nullMeasurableSet
    (measure_union_lt_top (f (-y)).lt_top (f 0).lt_top).ne (f y)
  have ub := measureReal_union_le (μ:=volume) (sh Z (-y) ∩ sh Z y) (sh Z 0 ∩ sh Z y)
  rw [union_inter_distrib_right] at u
  rw [pair h, pair h,sub_zero,show y - -y = 2*y by ring] at ub
  rw [pair h,zero_sub,neg_neg,l,l] at t
  rw [l] at u
  have s := measureReal_union_le (μ:=volume) (sh Z (-y)) (sh Z 0)
  have r := measureReal_union_le (μ:=volume) (sh Z (-y) ∪ sh Z 0) (sh Z y)
  rw [l,l] at s
  rw [l] at r
  change 0 ≤ 3*length Z - volume.real _ ∧ 3*length Z - volume.real _ ≤ _
  constructor <;> linarith

theorem corr {Z : Set ℝ} (h : MeasurableSet Z) (y : ℝ) :
    (∫⁻ x, Cluster.flag Z x * Cluster.flag Z (y+x)) = volume (Z ∩ sh Z y) := by
  rw [← Cluster.area _ (h.inter (shMeas h y))]
  apply lintegral_congr
  intro x
  by_cases a : x ∈ Z <;> by_cases b : y+x ∈ Z <;> simp [Cluster.flag,sh,a,b]

theorem Jmeas {Z : Set ℝ} (h : MeasurableSet Z) : Measurable (J Z) := by
  have a : Measurable (Cluster.flag Z) := measurable_const.indicator h
  have m : Measurable (Function.uncurry (fun y x : ℝ => Cluster.flag Z x * Cluster.flag Z (y+x))) :=
    (a.comp measurable_snd).mul (a.comp (measurable_fst.add measurable_snd))
  have r := m.lintegral_prod_right (ν:=volume)
  simp_rw [corr h] at r
  exact r.ennreal_toReal

theorem Jbound {Z : Set ℝ} (h : MeasurableSet Z) (fin : volume Z ≠ ⊤) (a b : ℝ) :
    (∫ y in Icc a b, J Z y) ≤ length Z ^ 2 := by
  have e (y : ℝ) : ENNReal.ofReal (J Z y) = volume (Z ∩ sh Z y) :=
    ENNReal.ofReal_toReal (measure_ne_top_of_subset inter_subset_left fin)
  rw [integral_eq_lintegral_of_nonneg_ae (f:=J Z) (μ:=volume.restrict (Icc a b)) (Eventually.of_forall
    (fun _ => measureReal_nonneg)) (Jmeas h).aestronglyMeasurable]
  simp_rw [e, ← corr h]
  have le := lintegral_mono_set (μ:=volume) (subset_univ (Icc a b))
    (f:=fun y => ∫⁻ x, Cluster.flag Z x * Cluster.flag Z (y+x))
  rw [Measure.restrict_univ,Cluster.correlation Z Z h h] at le
  simpa [length,Measure.real,pow_two] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top fin fin) le
end StefGeom

namespace StefGeom
open MeasureTheory Real Set Filter
theorem avgLoss {Z : Set ℝ} (h : MeasurableSet Z) (fin : volume Z ≠ ⊤)
    {t : ℝ} (ht : 0 < t) (hw : 0 < length Z) :
    (∫ y in Icc (-t) t, 3-length (addLabel Z y)/length Z) / (2*t)
      ≤ 5/4*(length Z /t) := by
  let μ := volume.restrict (Icc (-t) t)
  have int (a : ℝ) : Integrable (fun x => J Z (a*x)) μ := by
    have : IsFiniteMeasure μ := by unfold μ; infer_instance
    apply Integrable.of_bound ((Jmeas h).comp (measurable_const.mul measurable_id)).aestronglyMeasurable (length Z)
    apply Eventually.of_forall
    intro x
    change ‖J Z (a*x)‖ ≤ length Z
    rw [Real.norm_of_nonneg (show 0 ≤ J Z (a*x) from measureReal_nonneg)]
    exact measureReal_mono inter_subset_left fin
  have i : Integrable (J Z) μ := by simpa using int 1
  have maj (x : ℝ) : 3-length (addLabel Z x)/length Z ≤
      (2*J Z x + J Z (2*x)) / length Z := by
    apply (le_div_iff₀ hw).mpr; rw [sub_mul,div_mul_cancel₀ _ hw.ne']; exact (loss h fin x).2
  have nn (x : ℝ) : 0 ≤ 3-length (addLabel Z x)/length Z := by
    rw [sub_nonneg,div_le_iff₀ hw]
    linarith [(loss h fin x).1]
  have it : Integrable (fun x => 2*J Z x+J Z (2*x)) μ := (i.const_mul 2).add (int 2)
  have c := integral_mono_of_nonneg (Eventually.of_forall nn) (it.div_const (length Z))
    (Eventually.of_forall maj)
  rw [integral_div,integral_add (i.const_mul 2) (int 2),integral_const_mul] at c
  have j : (∫ x in Icc (-t) t, J Z (2*x)) ≤ (length Z)^2/2 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -t ≤ t),
        intervalIntegral.integral_comp_mul_left (J Z) (by norm_num : (2:ℝ) ≠ 0),
        intervalIntegral.integral_of_le (by linarith : 2 * -t ≤ 2*t), ← integral_Icc_eq_integral_Ioc,
        smul_eq_mul]
    linarith [Jbound h fin (2 * -t) (2*t)]
  unfold μ at c
  refine (div_le_div_of_nonneg_right c (show 0 ≤ 2*t by positivity)).trans ?_
  field_simp
  linarith [Jbound h fin (-t) t]
end StefGeom
#print axioms StefGeom.loss
#print axioms StefGeom.Jbound
#print axioms StefGeom.avgLoss
