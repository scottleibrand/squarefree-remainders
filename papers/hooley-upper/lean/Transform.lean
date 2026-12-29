import Harmonics
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
noncomputable section
open MeasureTheory Real Set Filter Topology StickFour
namespace PeakUpper

@[fun_prop] lemma charge_meas (t u : ℝ) : Measurable (charge t u) := by
  have h : Measurable (fun z : ℝ × Path => joint t u z.1 z.2) := by
    unfold joint
    fun_prop
  exact (measurable_id.pow_const 3).mul
    (StronglyMeasurable.integral_prod_right (f:=joint t u) h.stronglyMeasurable).measurable

lemma charge_bound (t u : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    charge t u x ∈ Icc (0:ℝ) (x^3) := by
  have hn (ω : Path) : 0 ≤ joint t u x ω := mul_nonneg (z_unit _ _).1 (z_unit _ _).1
  refine ⟨mul_nonneg (by positivity) (integral_nonneg hn),?_⟩
  apply mul_le_of_le_one_right (by positivity)
  have hi := integrable_const (μ := sticks) (1:ℝ)
  have h : ∀ ω, joint t u x ω ≤ 1 := fun _ =>
    (mul_le_of_le_one_right (z_unit _ _).1 (z_unit _ _).2).trans (z_unit _ _).2
  have hj : Integrable (joint t u x) sticks := by
    refine hi.mono' (by unfold joint; fun_prop) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (hn ω)]
    exact h ω
  simpa using integral_mono hj hi h

def D (t u a x : ℝ) := exp (-a*x)*charge t u x
def raw (t u a : ℝ) := ∫ x in Ioi (0:ℝ), D t u a x
def G (t u a : ℝ) := a^4 * raw t u a / 6

lemma gamma_int (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x^n * exp (-a*x)) (Ioi 0) := by
  simpa only [rpow_one,rpow_natCast] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(n:ℝ)) (p:=1) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) ha

lemma di (t u : ℝ) {a : ℝ} (ha : 0 < a) : IntegrableOn (D t u a) (Ioi 0) := by
  refine (gamma_int 3 ha).mono' (by unfold D; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have h := charge_bound t u (le_of_lt (mem_Ioi.mp hx))
  rw [D,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le h.1),mul_comm]
  exact mul_le_mul_of_nonneg_right h.2 (exp_pos _).le

lemma g_bound (t u : ℝ) {a : ℝ} (ha : 0 < a) : G t u a ∈ Icc (0:ℝ) 1 := by
  have h : raw t u a ≤ ∫ x in Ioi (0:ℝ), x^3 * exp (-a*x) := by
    apply integral_mono_ae (di t u ha) (gamma_int 3 ha)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [D,mul_comm]
    exact mul_le_mul_of_nonneg_right (charge_bound _ _ (le_of_lt (mem_Ioi.mp hx))).2 (exp_pos _).le
  have hn : 0 ≤ raw t u a := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (exp_pos _).le (charge_bound _ _ (le_of_lt (mem_Ioi.mp hx))).1
  have e := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<4) ha
  have h4 : Gamma 4 = 6 := by simp [Nat.factorial]
  rw [h4,show (4:ℝ)-1=↑(3:ℕ) by norm_num,show (4:ℝ)=↑(4:ℕ) by norm_num] at e
  simp only [rpow_natCast,← neg_mul] at e
  rw [e] at h
  unfold G
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ a^4*((1/a)^4*6)/6 := by gcongr
    _ = 1 := by field_simp

lemma raw_deriv (t u : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (raw t u) (∫ x in Ioi (0:ℝ), -x*D t u a x) a := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := D t u) (F' := fun b x => -x*D t u b x)
    (Ioi_mem_nhds (show a/2 < a by linarith)) ?_ (di t u ha) ?_ ?_
    (gamma_int 4 (half_pos ha)) ?_).2
  · filter_upwards with b
    unfold D
    fun_prop
  · unfold D
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro b hb
    have xp := mem_Ioi.mp hx
    have bp := mem_Ioi.mp hb
    have h := charge_bound t u xp.le
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos xp,D,
      abs_of_nonneg (mul_nonneg (exp_pos _).le h.1)]
    calc
      _ ≤ x*(exp (-(a/2)*x)*x^3) := by
        have := h.1
        have := h.2
        gcongr
      _ = _ := by ring
  · filter_upwards with x
    intro b _
    unfold D
    convert ((((hasDerivAt_id' b).neg.mul_const x).exp).mul_const (charge t u x)) using 1
    simp only [Pi.neg_apply]
    ring

#print axioms raw_deriv
#print axioms g_bound
end PeakUpper
