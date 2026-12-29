import Break

noncomputable section
open MeasureTheory Set Filter Topology StickFour Real
open scoped unitInterval
namespace PeakUpper

-- Beta density substitution and joint law adapted from the lower certificate's Peel.
lemma first_rest : sticks.map (fun ω => (ω 0,rest ω)) = law.prod sticks := by
  rw [independent.map_prod_eq_prod_map_map (measurable_pi_apply _ |>.aemeasurable)
    meas_rest.aemeasurable,rest_law]
  exact congrArg (fun μ => μ.prod sticks)
    (show sticks.map (fun ω => ω 0) = law from Measure.infinitePi_map_eval (fun _ => law) 0)

lemma beta_change (s : ℝ) (hs : 0 < s) (f : ℝ → ℝ) :
    s^3 * (∫ t : I, f (s*(t:ℝ)) ∂law) =
    (4/s) * ∫ p in Ioo (0:ℝ) s, (s-p)^3 * f p := by
  rw [law,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun x => ENNReal.toReal_ofReal (density_nn x),smul_eq_mul,density]
  let F (p : ℝ) := (s-p)^3*f p
  have e := unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
    (fun x => F (s*x))
  change (∫ x : I, F (s*(x:ℝ))) = ∫ x in Icc (0:ℝ) 1, F (s*x) at e
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left F hs.ne',mul_zero,mul_one,
    intervalIntegral.integral_of_le hs.le,integral_Ioc_eq_integral_Ioo,smul_eq_mul] at e
  calc
    _ = 4 * (∫ x : I, F (s*(x:ℝ))) := by
      rw [← integral_const_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      unfold F
      ring
    _ = _ := by rw [e]; dsimp only [F]; ring

def kernel (t u x : ℝ) := |cos (t*x/2)| * |cos (u*x/2)|
def joint (t u x : ℝ) (ω : Path) := Z ω (t*x) * Z ω (u*x)
def charge (t u x : ℝ) := x^3 * ∫ ω, joint t u x ω ∂sticks

@[fun_prop] lemma zmeas {X : Type*} [MeasurableSpace X] {f : X → Path} {g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => Z (f x) (g x)) :=
  (spectrum_measurable.comp (hf.prodMk (hg.div_const (2*π)))).norm

lemma volterra (t u x : ℝ) (hx : 0 < x) :
    x * charge t u x = 4 * ∫ y in Ioo (0:ℝ) x, kernel t u y * charge t u (x-y) := by
  let b (y : ℝ) (ω : Path) := kernel t u y * joint t u (x-y) ω
  let f (v : I × Path) := b (x*v.1) v.2
  let w (ω : Path) := (ω 0,rest ω)
  have hw : Measurable w := (measurable_pi_apply _).prodMk meas_rest
  have hf : Measurable f := by unfold f b kernel joint; fun_prop
  have e : joint t u x = f ∘ w := by
    funext ω
    dsimp only [joint,Function.comp_def,f,w,b,kernel]
    rw [z_break ω (t*x),z_break ω (u*x)]
    rw [show t*x*(1-(ω 0:ℝ)) = t*(x-x*(ω 0:ℝ)) by ring,
      show u*x*(1-(ω 0:ℝ)) = u*(x-x*(ω 0:ℝ)) by ring]
    simp only [mul_assoc]
    ring
  have hm : sticks.map w = law.prod sticks := first_rest
  have hi : Integrable f (law.prod sticks) := by
    rw [← hm,integrable_map_measure hf.aestronglyMeasurable hw.aemeasurable]
    refine (integrable_const (μ := sticks) (1:ℝ)).mono' (hf.comp hw).aestronglyMeasurable ?_
    filter_upwards with ω
    change ‖(f ∘ w) ω‖ ≤ 1
    rw [← e,joint,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (z_unit _ _).1 (z_unit _ _).1)]
    exact (mul_le_of_le_one_right (z_unit _ _).1 (z_unit _ _).2).trans (z_unit _ _).2
  have he : (∫ ω, joint t u x ω ∂sticks) = ∫ v : I, (∫ ω, b (x*v) ω ∂sticks) ∂law := by
    rw [e,Function.comp_def,← integral_map_of_stronglyMeasurable hw hf.stronglyMeasurable,hm,integral_prod _ hi]
  unfold charge
  rw [he,beta_change x hx (fun y => ∫ ω, b y ω ∂sticks),← mul_assoc,
    show x*(4/x)=4 by field_simp]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [b]
  rw [integral_const_mul]
  ring

#print axioms volterra
end PeakUpper
