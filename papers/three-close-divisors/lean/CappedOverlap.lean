import StefOverlap
import TripleCap
namespace StefGeom
open MeasureTheory Set Real Filter
open scoped ENNReal
noncomputable section

def mixed (A B : Set ℝ) (y : ℝ) := length (A ∩ sh B y)
def capped (A B : Set ℝ) (y : ℝ) := (A ∪ sh B (-y)) ∪ sh B y
def leakage (A B : Set ℝ) (y : ℝ) := length A+2*length B-length (capped A B y)
variable {A B : Set ℝ}
theorem point (_a : MeasurableSet A) (b : MeasurableSet B)
    (fa : volume A ≠ ⊤) (fb : volume B ≠ ⊤) (y : ℝ) :
    0 ≤ leakage A B y ∧ leakage A B y ≤ mixed A B (-y)+mixed A B y+J B (2*y) := by
  have f (r : ℝ) : volume (sh B r) ≠ ⊤ := by rw [shVol b];exact fb
  have l (r : ℝ) : volume.real (sh B r) = length B := by
    unfold Measure.real length;rw [shVol b];rfl
  have s := measureReal_union_add_inter₀ (μ:=volume) (shMeas b (-y)).nullMeasurableSet fa (f (-y))
  have t := measureReal_union_add_inter₀ (μ:=volume) (shMeas b y).nullMeasurableSet
    (measure_union_lt_top fa.lt_top (f (-y)).lt_top).ne (f y)
  have r := measureReal_union_le (μ:=volume) (A ∩ sh B y) (sh B (-y) ∩ sh B y)
  rw [union_inter_distrib_right,l] at t
  rw [pair b,show y- -y=2*y by ring] at r
  rw [l] at s
  have u := measureReal_union_le (μ:=volume) A (sh B (-y))
  have v := measureReal_union_le (μ:=volume) (A ∪ sh B (-y)) (sh B y)
  rw [l] at u v
  unfold leakage mixed capped length
  unfold length at s t u v
  constructor <;> linarith

theorem mixCorr (a : MeasurableSet A) (b : MeasurableSet B) (y : ℝ) :
    (∫⁻ x, Cluster.flag A x * Cluster.flag B (y+x)) = volume (A ∩ sh B y) := by
  rw [← Cluster.area _ (a.inter (shMeas b y))]
  apply lintegral_congr
  intro x
  by_cases u : x ∈ A <;> by_cases v : y+x ∈ B <;> simp [Cluster.flag,sh,u,v]

theorem mixMeas (a : MeasurableSet A) (b : MeasurableSet B) : Measurable (mixed A B) := by
  have u : Measurable (Cluster.flag A) := measurable_const.indicator a
  have v : Measurable (Cluster.flag B) := measurable_const.indicator b
  have m : Measurable (Function.uncurry (fun y x : ℝ => Cluster.flag A x * Cluster.flag B (y+x))) :=
    (u.comp measurable_snd).mul (v.comp (measurable_fst.add measurable_snd))
  have r := m.lintegral_prod_right (ν:=volume)
  simp_rw [mixCorr a b] at r
  exact r.ennreal_toReal

theorem mixBound (a : MeasurableSet A) (b : MeasurableSet B)
    (fa : volume A ≠ ⊤) (fb : volume B ≠ ⊤) (t : ℝ) :
    (∫ y in Icc (-t) t, mixed A B y) ≤ length A * length B := by
  have e (y : ℝ) : ENNReal.ofReal (mixed A B y) = volume (A ∩ sh B y) :=
    ENNReal.ofReal_toReal (measure_ne_top_of_subset inter_subset_left fa)
  rw [integral_eq_lintegral_of_nonneg_ae (f:=mixed A B) (μ:=volume.restrict (Icc (-t) t))
    (Eventually.of_forall (fun _ => measureReal_nonneg)) (mixMeas a b).aestronglyMeasurable]
  simp_rw [e, ← mixCorr a b]
  have le := lintegral_mono_set (μ:=volume) (subset_univ (Icc (-t) t))
    (f:=fun y => ∫⁻ x, Cluster.flag A x * Cluster.flag B (y+x))
  rw [Measure.restrict_univ,Cluster.correlation A B a b] at le
  simpa [length,Measure.real] using ENNReal.toReal_mono (ENNReal.mul_ne_top fa fb) le

theorem mixInt (a : MeasurableSet A) (b : MeasurableSet B) (fa : volume A ≠ ⊤)
    (t : ℝ) (g : ℝ → ℝ) (h : Measurable g) :
    IntegrableOn (fun x => mixed A B (g x)) (Icc (-t) t) := by
  apply Integrable.of_bound ((mixMeas a b).comp h).aestronglyMeasurable (length A)
  apply Eventually.of_forall
  intro x
  change ‖mixed A B (g x)‖ ≤ length A
  rw [Real.norm_of_nonneg (show 0 ≤ mixed A B (g x) from measureReal_nonneg)]
  exact measureReal_mono inter_subset_left fa

def density (t y : ℝ) := 3/(4*t)*(1-(y/t)^2)

theorem cappedLoss (a : MeasurableSet A) (b : MeasurableSet B)
    (fa : volume A ≠ ⊤) (fb : volume B ≠ ⊤) (sub : B ⊆ A)
    {t W : ℝ} (ht : 0 < t) (hw : length A ≤ W) :
    8*t*(∫ y in Icc (-t) t, density t y * leakage A B y) ≤
      5*W*(length A + 2*length B) := by
  have im := mixInt a b fa t (fun y => -y) measurable_id.neg
  have ip : IntegrableOn (mixed A B) (Icc (-t) t) := mixInt a b fa t id measurable_id
  have ij : IntegrableOn (fun y => J B (2*y)) (Icc (-t) t) :=
    mixInt b b fb t _ (measurable_const.mul measurable_id)
  have neg : (∫ y in Icc (-t) t, mixed A B (-y)) ≤ length A * length B := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -t ≤ t),
      intervalIntegral.integral_comp_neg (mixed A B),neg_neg,
      intervalIntegral.integral_of_le (by linarith : -t ≤ t),← integral_Icc_eq_integral_Ioc]
    exact mixBound a b fa fb t
  have j : (∫ x in Icc (-t) t, J B (2*x)) ≤ (length B)^2/2 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -t ≤ t),
        intervalIntegral.integral_comp_mul_left (J B) (by norm_num : (2:ℝ) ≠ 0),
        intervalIntegral.integral_of_le (by linarith : 2 * -t ≤ 2*t), ← integral_Icc_eq_integral_Ioc,
        smul_eq_mul]
    linarith [Jbound b fb (2 * -t) (2*t)]
  have pos (y) (hy : y ∈ Icc (-t) t) : 0 ≤ density t y := by
    unfold density
    have x := (div_le_iff₀ ht).mpr (show y ≤ 1*t by linarith [hy.2])
    have z := (le_div_iff₀ ht).mpr (show -1*t ≤ y by linarith [hy.1])
    exact mul_nonneg (by positivity) (by nlinarith)
  have upper : (∫ y in Icc (-t) t, density t y * leakage A B y) ≤
      ∫ y in Icc (-t) t, 3/(4*t)*(mixed A B (-y)+mixed A B y+J B (2*y)) := by
    apply integral_mono_of_nonneg _ (((im.add ip).add ij).const_mul _)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact mul_le_mul (show density t y ≤ 3/(4*t) by
        unfold density; exact mul_le_of_le_one_right (by positivity) (by nlinarith [sq_nonneg (y/t)]))
        (point a b fa fb y).2 (point a b fa fb y).1 (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact mul_nonneg (pos y hy) (point a b fa fb y).1
  have both : IntegrableOn (fun y => mixed A B (-y)+mixed A B y) (Icc (-t) t) := im.add ip
  rw [integral_const_mul,integral_add both ij,integral_add im ip] at upper
  apply TripleCap.loss (length A) (length B) W t _ measureReal_nonneg (measureReal_mono sub fa) hw
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : (0:ℝ)<4*t)] at upper
  linarith [mixBound a b fa fb t]
end
end StefGeom
#print axioms StefGeom.cappedLoss
