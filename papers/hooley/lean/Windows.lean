import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Fixed-width windows for arbitrary finite clouds, in unscaled log coordinates. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace DeltaLimit
structure Cloud where
  ids : Finset ℕ
  x : ℕ → ℝ
  mass : ℝ
  hm : 0 ≤ mass

namespace Cloud
variable (c : Cloud)
def count (w a : ℝ) : ℝ :=
  c.mass * ∑ i ∈ c.ids, (if c.x i ∈ Ioc a (a+w) then (1:ℝ) else 0)
def peak (w : ℝ) := ⨆ a, c.count w a
def smooth (k : ℝ → ℝ) (y : ℝ) := c.mass * ∑ i ∈ c.ids, k (y - c.x i)

lemma count_nn (w a : ℝ) : 0 ≤ c.count w a :=
  mul_nonneg c.hm (Finset.sum_nonneg fun i _ => by split <;> simp)

lemma peak_nn (w : ℝ) : 0 ≤ c.peak w := Real.iSup_nonneg (c.count_nn w)

lemma le_peak (w a : ℝ) : c.count w a ≤ c.peak w := by
  apply le_ciSup _ a
  refine ⟨c.mass * ∑ _i ∈ c.ids, (1:ℝ), ?_⟩
  rintro _ ⟨b, rfl⟩
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by split <;> simp) c.hm

structure Noise (k : ℝ → ℝ) : Prop where
  nn : ∀ z, 0 ≤ k z
  int : Integrable k
  prob : (∫ z, k z) = 1

variable {k : ℝ → ℝ}
lemma smooth_int (hk : Noise k) : Integrable (c.smooth k) :=
  (integrable_finsetSum c.ids fun i _ => hk.int.comp_sub_right (c.x i)).const_mul _

private lemma one_id (k : ℝ → ℝ) (x a w z : ℝ) :
    k z * (if x ∈ Ioc (a-z) (a-z+w) then (1:ℝ) else 0) =
    (Ioc (a-x) (a+w-x)).indicator k z := by
  by_cases h : x ∈ Ioc (a-z) (a-z+w)
  · rw [ite_eq_left h, indicator_of_mem, mul_one]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · rw [ite_eq_right h, indicator_of_notMem, mul_zero]
    exact fun hz => h ⟨by linarith [hz.1], by linarith [hz.2]⟩

private lemma sum_id (k : ℝ → ℝ) (a w : ℝ) :
    (fun z => k z * c.count w (a-z)) =
    fun z => c.mass * ∑ i ∈ c.ids,
      (Ioc (a-c.x i) (a+w-c.x i)).indicator k z := by
  funext z
  unfold count
  rw [mul_left_comm, Finset.mul_sum]
  simp_rw [one_id]

lemma count_int (hk : Noise k) (a w : ℝ) :
    Integrable (fun z => k z * c.count w (a-z)) := by
  rw [c.sum_id]
  exact (integrable_finsetSum c.ids fun i _ =>
    hk.int.indicator measurableSet_Ioc).const_mul _

lemma shifted (hk : Noise k) (a w : ℝ) :
    (∫ z, k z * c.count w (a-z)) =
    ∫ y in Ioc a (a+w), c.smooth k y := by
  rw [c.sum_id, integral_const_mul, integral_finsetSum _ (fun i _ =>
    hk.int.indicator measurableSet_Ioc)]
  unfold smooth
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    (hk.int.comp_sub_right (c.x i)).integrableOn)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_indicator measurableSet_Ioc,
    ← integral_sub_right_eq_self ((Ioc (a-c.x i) (a+w-c.x i)).indicator k) (c.x i)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [indicator, mem_Ioc, sub_lt_sub_iff_right, sub_le_sub_iff_right]

/-- Averaging never increases the maximum, even with unbounded noise. -/
theorem lower (hk : Noise k) (a w : ℝ) :
    (∫ y in Ioc a (a+w), c.smooth k y) ≤ c.peak w := by
  rw [← c.shifted hk]
  have h := integral_mono (c.count_int hk a w) (hk.int.mul_const (c.peak w))
    (fun z => mul_le_mul_of_nonneg_left (c.le_peak w (a-z)) (hk.nn z))
  simpa [integral_mul_const, hk.prob] using h

theorem upper (hk : Noise k) (a w d : ℝ) :
    (∫ z in Icc (-d) d, k z) * c.count w a ≤
    ∫ y in Ioc (a-d) (a-d+(w+2*d)), c.smooth k y := by
  rw [← c.shifted hk, ← integral_mul_const]
  refine le_trans (setIntegral_mono_on (hk.int.mul_const _).integrableOn
    (c.count_int hk (a-d) (w+2*d)).integrableOn measurableSet_Icc ?_)
    (setIntegral_le_integral (c.count_int hk _ _)
      (Eventually.of_forall fun z => mul_nonneg (hk.nn z) (c.count_nn _ _)))
  intro z hz
  apply mul_le_mul_of_nonneg_left _ (hk.nn z)
  apply mul_le_mul_of_nonneg_left _ c.hm
  refine Finset.sum_le_sum fun i _ => ?_
  split
  next h =>
    rw [ite_eq_left (show c.x i ∈ Ioc _ _ from
      ⟨by linarith [h.1, hz.1], by linarith [h.2, hz.2]⟩)]
  next => split <;> simp

lemma len (a w b : ℝ) (hw : 0 ≤ w) :
    (∫ _ : ℝ in Ioc a (a+w), b) = w*b := by
  rw [setIntegral_const, Real.volume_real_Ioc, add_sub_cancel_left, max_eq_left hw,
    smul_eq_mul]

theorem top_bound {w d H R : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d) (hd1 : d < 1)
    (hk : Noise k) (hp : 1-d ≤ ∫ z in Icc (-d) d, k z)
    (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hi : ∀ y, c.smooth k y ≤ H + R) :
    c.peak w ≤ ((w+2*d)/(1-d))*(H+R) := by
    refine Real.iSup_le (fun b => ?_) (by positivity)
    have h := (mul_le_mul_of_nonneg_right hp (c.count_nn w b)).trans
      ((c.upper hk b w d).trans (setIntegral_mono_on (c.smooth_int hk).integrableOn
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioc (fun y _ => hi y)))
    rw [len _ _ _ (by positivity)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith), mul_comm]
    exact h

end Cloud
end DeltaLimit
