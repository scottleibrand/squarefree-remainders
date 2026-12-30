import Envelope
open MeasureTheory Real StickFour DeltaLimit Set Filter Topology
noncomputable section
namespace PeakUpper

abbrev plane := (volume : Measure ℝ).prod (volume : Measure ℝ)
abbrev paths := (volume.restrict (Ioi (0:ℝ))).prod sticks
def mix (p : ℝ × ℝ) (q : ℝ × Path) :=
  q.1^3 * exp (-1*q.1) * joint p.1 p.2 q.1 q.2

lemma xpos : ∀ᵐ q ∂paths, 0 < q.1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

lemma mix_pos (p : ℝ × ℝ) (q : ℝ × Path) (h : 0 < q.1) : 0 ≤ mix p q :=
  mul_nonneg (by positivity) (mul_nonneg (z_unit _ _).1 (z_unit _ _).1)

lemma mix_int (p : ℝ × ℝ) : Integrable (mix p) paths := by
  refine ((gamma_int 3 zero_lt_one).comp_fst sticks).mono'
    (by unfold mix joint; fun_prop) ?_
  filter_upwards [xpos] with q h
  rw [Real.norm_eq_abs,abs_of_nonneg (mix_pos p q h)]
  exact mul_le_of_le_one_right (by positivity)
    ((mul_le_of_le_one_right (z_unit _ _).1 (z_unit _ _).2).trans (z_unit _ _).2)

lemma mix_raw (p : ℝ × ℝ) : (∫ q, mix p q ∂paths) = raw p.1 p.2 1 := by
  rw [integral_prod _ (mix_int p)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [mix,D,charge,integral_const_mul]
  ring

lemma zmass (ω : Path) {x : ℝ} (h : 0 < x) :
    (∫ t, Z ω (t*x)) = (2*π/x)*mass ω := by
  have e := Measure.integral_comp_mul_right (fun t => ‖bits (piece ω) t‖) (x/(2*π))
  rw [abs_of_pos (by positivity),inv_div,smul_eq_mul] at e
  simpa only [Z,mass,← mul_div_assoc] using e

lemma inner (ω : Path) :
    (∫ x in Ioi (0:ℝ), ∫ p, mix p (x,ω) ∂plane) = (2*π)^2 * mass ω ^ 2 := by
  have e : (∫ x in Ioi (0:ℝ), x * exp (-1*x)) = 1 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<2) zero_lt_one
    norm_num [Gamma_nat_eq_factorial] at h
    simpa using h
  calc
    _ = ∫ x in Ioi (0:ℝ), x*exp (-1*x)*((2*π)^2 * mass ω ^ 2) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have h := mem_Ioi.mp hx
      simp only [mix,joint,integral_const_mul]
      rw [integral_prod_mul (fun t => Z ω (t*x)) (fun t => Z ω (t*x)),zmass ω h]
      field_simp
    _ = _ := by rw [integral_mul_const,e,one_mul]

def cap (p : ℝ × ℝ) := min 1 (exp (-penalty (harmonics p.1 p.2) 1))

theorem plane_bound (hc : Integrable cap plane) :
    Integrable (fun ω => mass ω ^ 2) sticks ∧
    (∫ ω, mass ω ^ 2 ∂sticks) * π^2 ≤ 3/2 * ∫ p, cap p ∂plane := by
  have le (p : ℝ × ℝ) : (∫ q, mix p q ∂paths) ≤ 6*cap p := by
    rw [mix_raw,mul_comm]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<6)).mp (envelope p.1 p.2)
  have hi : Integrable (Function.uncurry mix) (plane.prod paths) := by
    rw [integrable_prod_iff (by unfold Function.uncurry mix joint; fun_prop)]
    refine ⟨Filter.Eventually.of_forall mix_int,(hc.const_mul 6).mono' ?_ ?_⟩
    · exact (show Measurable (fun z : (ℝ × ℝ) × ℝ × Path => ‖mix z.1 z.2‖)
        by unfold mix joint; fun_prop).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (le p)
    filter_upwards [xpos] with q h
    exact (Real.norm_eq_abs _).trans (abs_of_nonneg (mix_pos p q h))
  have hm := hi.integral_prod_right.integral_prod_right
  simp only [Function.uncurry_apply_pair,inner] at hm
  have massi := hm.const_mul ((2*π)^2)⁻¹
  simp only [← mul_assoc,inv_mul_cancel₀ (by positivity : (2*π)^2 ≠ 0),one_mul] at massi
  refine ⟨massi,?_⟩
  have z := integral_mono hi.integral_prod_left (hc.const_mul 6) le
  change (∫ p, ∫ q, mix p q ∂paths ∂plane) ≤ _ at z
  erw [integral_integral_swap hi,integral_prod_symm _ hi.integral_prod_right] at z
  simp only [Function.uncurry_apply_pair,inner,integral_const_mul] at z
  linarith only [z]

#print axioms plane_bound

theorem upper (hc : Integrable cap plane)
    (h : (∫ p, cap p ∂plane) ≤ 8*(compact+9/100)) :
    ∃ c : ℝ, c < 2.71 ∧ ∀ w : ℝ, 0 < w → Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (⨆ a : ℝ, (↑(n.divisors.filter fun d : ℕ =>
          Real.log d ∈ Ioc a (a + w)).card : ℝ)) ^ 2) /
            (x * Real.log x)) Filter.atTop (𝓝 (w ^ 2 * c)) := by
  obtain ⟨hi,hb⟩ := plane_bound hc
  exact transfer hi (by linarith only [h,hb])

#print axioms upper
end PeakUpper
