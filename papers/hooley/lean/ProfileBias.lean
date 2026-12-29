import ProfileProduct
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! A small bias removes the real zeros of each fair bit. Its cost
is controlled by total mass, independently of the number of bits. -/
noncomputable section
open Finset Real DeltaLimit
namespace DivisorProfile

def biased (δ : ℝ) (z : ℂ) : ℂ :=
  δ + (1-(δ:ℂ)) * ((1 + Complex.exp (Complex.I * ((-2*π : ℝ) : ℂ) * z))/2)

lemma biased_at (δ u r : ℝ) :
    biased δ (↑(u*r:ℝ)) = δ + (1-(δ:ℂ))*bit u r := by
  unfold biased bit phase wave
  rw [show Complex.I * ((-2*π : ℝ) : ℂ) * (↑(u*r:ℝ)) =
      Complex.I * (↑(2*π*u*(-r):ℝ)) by push_cast; ring]

lemma biased_unit {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (u r : ℝ) :
    ‖biased δ (↑(u*r:ℝ))‖ ≤ 1 := by
  rw [biased_at]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hδ.le,
    Real.norm_of_nonneg (sub_nonneg.mpr hd)]
  nlinarith [bit_norm u r]

lemma biased_slit {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (t : ℝ) :
    biased δ t ∈ Complex.slitPlane := by
  rw [← mul_one t,biased_at,Complex.mem_slitPlane_iff]
  left
  have br : 0 ≤ (bit t 1).re := by
    unfold bit
    rw [Complex.div_ofNat_re,Complex.add_re,Complex.one_re]
    have hl := (abs_le.mp ((Complex.abs_re_le_norm (phase (-1) t)).trans
      (wave_one _).le)).1
    linarith
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.sub_re,
    Complex.one_re,Complex.sub_im,Complex.one_im,Complex.ofReal_im,sub_zero,zero_mul]
  exact add_pos_of_pos_of_nonneg hδ (mul_nonneg (sub_nonneg.mpr hd) br)

def biasedProduct (δ : ℝ) (x n : ℕ) (u : ℝ) : ℂ :=
  ∏ p ∈ n.primeFactors, biased δ (↑(u*ratio x p:ℝ))

lemma biased_error {x n : ℕ} (h : Valid x n) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (u : ℝ) :
    ‖simple x n u - biasedProduct δ x n u‖ ≤ δ * |2*π*u| := by
  refine (prod_diff _ _ _ (fun _ _ => bit_norm _ _) (fun _ _ => biased_unit hδ hd _ _)).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_right
    (show 0 ≤ δ * |2*π*u| by positivity) (first h))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [biased_at, show bit u (ratio x p) - (δ + (1-(δ:ℂ))*bit u (ratio x p)) =
    δ * (bit u (ratio x p)-1) by ring,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hδ.le,mul_assoc]
  have hb := bit_cost u (ratio x p)
  rw [abs_of_nonneg (ratio_mem h hp).1] at hb
  exact mul_le_mul_of_nonneg_left hb hδ.le

private def clogBit (δ : ℝ) (z : ℂ) := Complex.log (biased δ z)

private lemma log_zero (δ : ℝ) : clogBit δ 0 = 0 := by
  unfold clogBit biased
  rw [mul_zero,Complex.exp_zero,show (1 + (1:ℂ)) / 2 = 1 by norm_num,
    mul_one,add_sub_cancel,Complex.log_one]

def logSlope (δ : ℝ) (t : ℝ) : ℂ :=
  (Function.update (fun z => (clogBit δ z - clogBit δ 0) / (z-0)) 0
    (deriv (clogBit δ) 0)) (t:ℂ)

lemma slope_continuous {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) : Continuous (logSlope δ) := by
  have h (t : ℝ) : DifferentiableAt ℂ (clogBit δ) t := by
    apply DifferentiableAt.clog _ (biased_slit hδ hd t)
    unfold biased
    fun_prop
  rw [continuous_iff_continuousAt]
  intro t
  let g := Function.update (fun z => (clogBit δ z - clogBit δ 0) / (z-0)) 0 (deriv (clogBit δ) 0)
  suffices ct : ContinuousAt g (t:ℂ) from ct.comp Complex.continuous_ofReal.continuousAt
  unfold g
  rcases eq_or_ne t 0 with rfl|ht
  · rw [Complex.ofReal_zero]
    simpa only [Complex.ofReal_zero] using (h 0).hasDerivAt.continuousAt_div
  · have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht
    rw [continuousAt_update_of_ne hn]
    exact ((h t).continuousAt.sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hn)

lemma slope_exp {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (t : ℝ) :
    Complex.exp (logSlope δ t * t) = biased δ t := by
  suffices logSlope δ t * t = clogBit δ t by
    rw [this,clogBit,Complex.exp_log (Complex.slitPlane_ne_zero (biased_slit hδ hd t))]
  rcases eq_or_ne t 0 with rfl|ht
  · rw [Complex.ofReal_zero,mul_zero,log_zero]
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  rw [logSlope,Function.update_of_ne hn,log_zero,sub_zero,sub_zero,div_mul_cancel₀ _ hn]

#print axioms biased_error
#print axioms slope_continuous
#print axioms slope_exp
end DivisorProfile
