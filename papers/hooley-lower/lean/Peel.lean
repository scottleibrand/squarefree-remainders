import Process

/-! First-break recursion in physical coordinates. -/
noncomputable section
open MeasureTheory Set Filter Topology StickFour
open scoped unitInterval
namespace Peaks

lemma state_split (s : ℝ) (hs : 0 < s) :
    ∀ᵐ ω ∂sticks, state s ω = put (s*(ω 0:ℝ)) (state (s-s*(ω 0:ℝ)) (rest ω)) := by
  have iv : ∀ᵐ v : I ∂law, (v : ℝ) < 1 := by
    have ne : ∀ᵐ v : I ∂law, v ≠ 1 := by
      rw [ae_iff]
      simp only [not_not,Set.ofPred_eq_eq_singleton]
      unfold law; exact measure_singleton _
    filter_upwards [ne] with v hv
    exact lt_of_le_of_ne v.2.2 (fun h => hv (Subtype.ext h))
  have hd : ∀ᵐ ω ∂sticks, (ω 0:ℝ) < 1 := by
    apply ae_of_ae_map (f:=fun ω : Path => ω 0) (measurable_pi_apply _ |>.aemeasurable)
      (p:=fun v : I => (v:ℝ)<1)
    rw [show sticks.map (fun ω => ω 0) = law from Measure.infinitePi_map_eval (fun _ => law) 0]
    exact iv
  have ht : ∀ᵐ ω ∂sticks, Integrable (fun u => ‖DeltaLimit.bits (piece (rest ω)) u‖) := by
    apply ae_of_ae_map (μ:=sticks) meas_rest.aemeasurable
      (p:=fun t => Integrable (fun u => ‖DeltaLimit.bits (piece t) u‖) volume)
    rw [rest_law]; exact identification.1
  filter_upwards [hd,ht] with ω hv hi
  refine Prod.ext ?_ ?_
  · change s*biggest ω = max _ ((s-s*↑(ω 0))*biggest (rest ω))
    rw [biggest_split ω hv,mul_max_of_nonneg _ _ hs.le,← mul_assoc,mul_sub,mul_one]
  ext x
  change form ω (x/s)/s = shift _ _ _
  rw [density_split ω hv hi,shift_eval]
  have hr := sub_pos.mpr hv
  let r := 1-(ω 0:ℝ)
  rw [show s-s*(ω 0:ℝ) = s*r by dsimp only [r]; ring]
  change _ = (form (rest ω) (x/(s*r))/(s*r)+form (rest ω)
    ((x-s*(ω 0:ℝ))/(s*r))/(s*r))/2
  rw [show x/(s*r)=x/s/r by rw [div_div],show (x-s*(ω 0:ℝ))/(s*r)=(x/s-(ω 0:ℝ))/r by
    dsimp only [r]; field_simp]
  dsimp only [r]
  field_simp

def charge (s : ℝ) (F : State → ℝ) := s^3 * ∫ ω, F (state s ω) ∂sticks

lemma charge_m {X : Type*} [MeasurableSpace X] {s : X → ℝ} {F : X → State → ℝ}
    (hs : Measurable s) (hf : Measurable (Function.uncurry F)) :
    Measurable (fun x => charge (s x) (F x)) := by
  refine (hs.pow_const 3).mul ?_
  exact (StronglyMeasurable.integral_prod_right (f:=fun x ω => F x (state (s x) ω))
    (hf.comp (measurable_fst.prodMk (state_m (hs.comp measurable_fst)
    measurable_snd))).stronglyMeasurable).measurable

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

lemma first_peel {s : ℝ} (hs : 0 < s) {F : State → ℝ} (hf : Measurable F)
    (hi : Integrable (fun ω => F (state s ω)) sticks) :
    charge s F = (4/s)* ∫ p in Ioo (0:ℝ) s, charge (s-p) (fun z => F (put p z)) := by
  let b (p : ℝ) (ω : Path) := F (put p (state (s-p) ω))
  let u (t : I × Path) := b (s*t.1) t.2
  let w (ω : Path) := (ω 0,rest ω)
  have hw : Measurable w := (measurable_pi_apply _).prodMk meas_rest
  have hu : Measurable u := by dsimp only [u,b]; fun_prop
  have e : (fun ω => F (state s ω)) =ᵐ[sticks] (u ∘ w) :=
    (state_split s hs).mono fun ω h => congrArg F h
  have hmap : sticks.map w = law.prod sticks := first_rest
  have hi' : Integrable u (law.prod sticks) := by
    rw [← hmap,integrable_map_measure hu.aestronglyMeasurable hw.aemeasurable]
    exact hi.congr e
  have g : (∫ ω, F (state s ω) ∂sticks) =
      ∫ t : I, (∫ ω, b (s*t) ω ∂sticks) ∂law := by
    rw [integral_congr_ae e]
    change (∫ ω, u (w ω) ∂sticks) = _
    rw [← integral_map_of_stronglyMeasurable hw hu.stronglyMeasurable,
      hmap,integral_prod _ hi']
  unfold charge
  rw [g,beta_change s hs (fun p => ∫ ω, b p ω ∂sticks)]

#print axioms first_peel
end Peaks
