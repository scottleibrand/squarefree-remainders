import Triangle

/-! Weighted disintegration at the largest piece, proved from the first break.
The two possible expansion orders differ only on the diagonal of a triangle.
After averaging over the first break the discrepancy contracts by 4/5. -/
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

variable {s : ℝ} {F : State → ℝ}

lemma size_split (h : Test F) (hs : 0 < s) :
    weighted s F - exposed s F =
    (4/s) * ∫ p in Ioo (0:ℝ) s, weighted (s-p) (after p F) - exposed (s-p) (after p F) := by
  let X (p : ℝ) := charge (s-p) (fun z => size F (put p z))
  let Y (p : ℝ) := charge (s-p) (before p F)
  let Z (p : ℝ) := weighted (s-p) (after p F)
  have ix : IntegrableOn X (Ioo (0:ℝ) s) := row_int
    (G:=fun p z => size F (put p z)) ((size_m h.meas).comp put_meas) (B:=s)
    (fun _ hp z hz => h.size_bound _ (range_put hp hz))
  have iy : IntegrableOn Y (Ioo (0:ℝ) s) := h.before_int s
  have iz : IntegrableOn Z (Ioo (0:ℝ) s) := row_int
    (G:=fun p => size (after p F)) (measurable_snd.fst.mul (after_m measurable_fst h.meas measurable_snd))
    (B:=s) (fun p hp z hz => ((h.afterT p).size_bound z hz).trans (sub_le_self s hp.1.le))
  have it : IntegrableOn (fun p => (s-p) * Y p) (Ioo (0:ℝ) s) := by
    have m : Measurable Y := charge_m (F:=fun p => before p F)
      (measurable_const.sub measurable_id) (before_m measurable_fst h.meas measurable_snd)
    refine ((iy.norm).const_mul s).mono'
      (((measurable_const.sub measurable_id).mul m).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    rw [norm_mul,Real.norm_of_nonneg (sub_pos.mpr hp.2).le]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ hp.1.le) (norm_nonneg _)
  have l : weighted s F = (4/s) * ∫ p in Ioo (0:ℝ) s, X p :=
    first_peel hs (size_m h.meas) (test_int hs (size_m h.meas) h.size_bound)
  have e : exposed s F = (4/s) * ∫ p in Ioo (0:ℝ) s, s * Y p := by
    unfold exposed Y
    rw [integral_const_mul,← mul_assoc,div_mul_cancel₀ _ hs.ne']
  rw [l,e,← mul_sub,← integral_sub ix (iy.const_mul s),
    setIntegral_congr_fun measurableSet_Ioo (fun p hp => h.split p hp),
    integral_sub iz it,(h.exchange hs).1,integral_sub iz (h.exchange hs).2]

lemma gap_bound (h : Test F) (hs : 0 < s) :
    ‖weighted s F - exposed s F‖ ≤ 5*s^4 := by
  have i := charge_bound hs (F:=size F) h.size_bound
  have j : ‖∫ p in Ioo (0:ℝ) s, charge (s-p) (before p F)‖ ≤ s^3*s := by
    have k : ∀ᵐ p ∂volume.restrict (Ioo (0:ℝ) s),
        ‖charge (s-p) (before p F)‖ ≤ s^3 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
      apply le_trans (charge_bound (F:=before p F) (sub_pos.mpr hp.2)
        (fun z _ => (h.beforeT p).small z))
      rw [mul_one]
      gcongr <;> linarith [hp.1,hp.2]
    have v := norm_integral_le_of_norm_le (integrable_const _) k
    rw [setIntegral_const,Real.volume_real_Ioo_of_le hs.le,sub_zero,smul_eq_mul,mul_comm] at v
    exact v
  apply (norm_sub_le _ _).trans
  rw [exposed,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤4)]
  unfold weighted
  linarith

lemma gap_iter (n : ℕ) (h : Test F) (hs : 0 < s) :
    ‖weighted s F - exposed s F‖ ≤ 5*(4/5)^n*s^4 := by
  induction n generalizing F s with
  | zero => simpa using gap_bound h hs
  | succ n ih =>
    rw [size_split h hs,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 4/s)]
    have i : IntegrableOn (fun p : ℝ => 5*(4/5)^n*(s-p)^4) (Ioo (0:ℝ) s) :=
      (by fun_prop : Continuous (fun p : ℝ => 5*(4/5)^n*(s-p)^4)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    apply le_trans (mul_le_mul_of_nonneg_left
      (norm_integral_le_of_norm_le i ((ae_restrict_mem measurableSet_Ioo).mono
        fun p hp => ih (h.afterT p) (sub_pos.mpr hp.2))) (by positivity))
    rw [integral_const_mul,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs.le,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^4),integral_pow,
      sub_self,sub_zero,pow_succ (4/5:ℝ)]
    norm_num
    exact le_of_eq (by field_simp)

theorem size_bias (h : Test F) (hs : 0 < s) :
    weighted s F = exposed s F := by
  have u : Tendsto (fun n : ℕ => 5*(4/5)^n*s^4) atTop (𝓝 (0:ℝ)) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)).const_mul 5).mul_const (s^4)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto u
    (Eventually.of_forall fun n => gap_iter n h hs)))

#print axioms size_bias
end Peaks
