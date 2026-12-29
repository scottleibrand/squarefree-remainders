import ProfileLaw
import ProfileObservable
import ProfileConvergence

/-! Shared transfer from arithmetic to a specified law. The upper bound on the
repeated-prime error only uses the first moment. -/
noncomputable section
open Real Filter Topology MeasureTheory DeltaLimit
namespace DivisorProfile

variable {R : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → Space} {Y : Ω → ℝ → ℂ}

lemma BandTest.integrable (T : BandTest R) (hR : 0 < R) (hz : Measurable Z)
    (hy : ∀ ω, Supported (Z ω) (Y ω)) : Integrable (fun ω => T.eval (Y ω)) μ := by
  choose g gc h using fun n : ℕ =>
    T.approx hR (show 0 < 1 / ((n:ℝ)+1) by positivity)
  have m : Measurable (fun ω => T.eval (Y ω)) := by
    refine measurable_of_tendsto_metrizable (f:=fun n ω => g n (Z ω))
      (fun i => (gc i).measurable.comp hz) (tendsto_pi_nhds.mpr ?_)
    intro ω
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat)
    intro n
    rw [dist_comm,Real.dist_eq]
    exact h n _ _ (hy ω)
  refine ((test_integrable hz (gc 0)).norm.add (integrable_const (1:ℝ))).mono'
    m.aestronglyMeasurable ?_
  filter_upwards with ω
  have e : ‖T.eval (Y ω) - g 0 (Z ω)‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs,Nat.cast_zero,zero_add,div_one] using h 0 _ _ (hy ω)
  exact (norm_le_norm_sub_add _ (g 0 (Z ω))).trans
    ((add_le_add_left e _).trans_eq (add_comm _ _))

lemma BandTest.simple_limit (T : BandTest R) (hR : 0 < R) (hz : Measurable Z)
    (hm : ProfileLaw μ Z) (hy : ∀ ω, Supported (Z ω) (Y ω)) :
    Tendsto (fun x => average x fun n => T.eval (simple x n)) atTop
      (𝓝 (∫ ω, T.eval (Y ω) ∂μ)) := by
  apply limit_by_approx
  intro ε he
  obtain ⟨g,hg,h⟩ := T.approx hR he
  refine ⟨_,_,continuous_to_law hz hm hg,
    integral_dist (test_integrable hz hg) (T.integrable hR hz hy) ?_,?_⟩
  · exact Eventually.of_forall fun ω => by rw [abs_sub_comm]; exact h _ _ (hy ω)
  filter_upwards [eventually_ge_atTop 2] with x hx
  exact average_dist (by omega : 1 ≤ x)
    (fun n hn => h _ _ (prime_support (valid_of_mem hx hn)))

lemma BandTest.prime_diff (T : BandTest R) (hR : 0 < R) {x n : ℕ} (h : Valid x n) :
    |T.eval (phi n (log x)⁻¹) - T.eval (simple x n)| ≤
      T.cost * (0 + 3*(2*π*R)*(1 - moment x n 0)) := by
  have hp := sub_nonneg.mpr (moment_mem h 0).2
  refine T.compare _ _ (by unfold phi phase wave; fun_prop) (prime_support h).cont _
    (by positivity) ?_
  intro u hu
  refine ⟨phi_unit _ _ _,(simple_unit _ _ _).trans (by norm_num),?_⟩
  rw [zero_add]
  exact (simple_error h u).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (frequency hu) (by norm_num)) hp)

theorem BandTest.transfer (T : BandTest R) (hR : 0 < R) (hz : Measurable Z)
    (hm : ProfileLaw μ Z) (hf : Full) (hy : ∀ ω, Supported (Z ω) (Y ω)) :
    Tendsto (fun x => average x fun n => T.eval (phi n (log x)⁻¹)) atTop
      (𝓝 (∫ ω, T.eval (Y ω) ∂μ)) := by
  apply limit_by_approx
  intro ε he
  refine ⟨_,_,T.simple_limit hR hz hm hy,(by rw [sub_self,abs_zero]; exact he.le),?_⟩
  have h := penalty hf T.cost (3*(2*π*R)) 0
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop 2,h.eventually_lt_const he] with x hx he'
  refine le_trans (average_abs ?_) he'.le
  exact fun n hn => T.prime_diff hR (valid_of_mem hx hn)

#print axioms BandTest.integrable
#print axioms BandTest.transfer
end DivisorProfile
