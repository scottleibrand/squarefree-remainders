/- Modified from Hoonseok Yoon, CP13, for Lean 4.35. Proof tactics only. See NOTICE.md. -/
import Rigidity.RateFinite

namespace Rigidity
open Real Filter
open scoped Topology
noncomputable section

theorem beta_rate_bound {z : ℝ} (hz : limitingExponent z) {k : ℕ} (hk : 2 ≤ k) :
    beta k ≤ (k:ℝ)^(-1/z) := by
  obtain ⟨_,hd,_,he⟩ := rate_data hk
  have hl := (rate_le_lower hk).trans_eq hz.2.2.2.1
  rw [he,EReal.coe_le_coe_iff] at hl
  have h := (div_le_iff₀ hd).mp hl
  rw [one_div,log_inv] at h
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [← log_le_log_iff (beta_regular hk).1 (by positivity),log_rpow hp,div_mul_eq_mul_div,
    le_div_iff₀ hz.1]
  linarith

theorem threshold_rate_bound (h : restrictRule) {z : ℝ} (hz : limitingExponent z)
    {k : ℕ} (hk : 2 ≤ k) :
    ((k:ℝ)-1)^(-1/z) ≤ separationThreshold k := by
  have hp : 0 < (k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < k by omega))
  have hs := threshold_pos hk
  have he : z * -log (separationThreshold k) ≤ log ((k:ℝ)-1) := by
    by_cases hu : separationThreshold k = 1
    · rw [hu,log_one,neg_zero,mul_zero]
      exact log_nonneg (by linarith [show (2:ℝ) ≤ k by exact_mod_cast hk])
    have hn := neg_pos.mpr (log_neg hs (lt_of_le_of_ne (separationThreshold_mem_unit k).2 hu))
    by_contra! hc
    obtain ⟨x,hx,hx'⟩ := exists_between ((div_lt_iff₀ hn).2 hc)
    have hn' : 0 ≤ log ((k:ℝ)-1) := log_nonneg
      (by linarith [show (2:ℝ) ≤ k by exact_mod_cast hk])
    have hb := threshold_log_bound h hk ((div_nonneg hn' hn.le).trans_lt hx)
      (hz.2.2.2.1.symm ▸ EReal.coe_lt_coe_iff.mpr hx')
    exact (not_le.mpr hx) ((le_div_iff₀ hn).2 hb)
  rw [← log_le_log_iff (by positivity) hs,log_rpow hp,div_mul_eq_mul_div,div_le_iff₀ hz.1]
  linarith

theorem fixed_rate_of_restriction (h : restrictRule) {z : ℝ} (hz : limitingExponent z) :
    fixedRate z := by
  intro k hk
  have hu := beta_rate_bound hz hk
  have hl := threshold_rate_bound h hz hk
  have hc := (separation_bounds hk).2
  exact ⟨by linarith,hu,hl,by linarith⟩

theorem geometric_choice {z : ℝ} (hz : limitingExponent z) : geometricChoice z := by
  intro γ hγ
  have hp := hz.1
  have hg := hp.trans hγ
  have hr : 0 < 1/z - 1/γ := sub_pos.mpr (one_div_lt_one_div_of_lt hp hγ)
  have ht := (tendsto_rpow_atTop hr).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨k,hk,h⟩ := ((eventually_ge_atTop (2:ℕ)).and
    (ht.eventually (eventually_gt_atTop 100))).exists
  have hkp : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hk0 := zero_lt_one.trans hkp
  let a := (k:ℝ)^(-(1/γ))
  have ha : 0 < a := rpow_pos_of_pos hk0 _
  have hc : a < 1 := rpow_lt_one_of_one_lt_of_neg hkp (by exact neg_neg_of_pos (by positivity))
  have he : a^γ = (k:ℝ)⁻¹ := by
    unfold a
    rw [← rpow_mul hk0.le,neg_mul,div_mul_cancel₀ _ hg.ne',rpow_neg_one]
  have hs : separationThreshold k < a := calc
    _ ≤ 100 * beta k := (separation_bounds hk).2
    _ ≤ 100 * (k:ℝ)^(-1/z) := mul_le_mul_of_nonneg_left (beta_rate_bound hz hk) (by norm_num)
    _ < (k:ℝ)^(1/z-1/γ) * (k:ℝ)^(-1/z) := mul_lt_mul_of_pos_right h (by positivity)
    _ = a := by rw [← rpow_add hk0]; unfold a; congr 1; ring
  refine ⟨k,hk,a,hs,hc,?_⟩
  rw [he,← div_eq_mul_inv,div_lt_iff₀ hk0]
  linarith

end
end Rigidity
