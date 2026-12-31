import BendUpper
import BendTail

/-! The linear density bound is stable through any number of exceptional
initial steps whose mean is at most b. All area charges on them may be
discarded. -/
noncomputable section
open Real Set MeasureTheory
namespace AiryODE.Bend
open Smoothing
variable {s b y q : ℝ} {f : ℝ → ℝ}

theorem primitive (hs : 0 < s) (y b t : ℝ) :
    HasDerivAt (fun r => exp (-(s⁻¹*r)) * (r-y-b))
      (pdf s t * (y-(t-s)+b)) t := by
  have p := (((hasDerivAt_id' t).const_mul (s⁻¹)).neg.exp).mul
    (((hasDerivAt_id' t).sub_const y).sub_const b)
  convert p using 1
  simp only [Pi.neg_apply]
  unfold pdf
  field_simp
  ring

theorem linear_eq (hs : 0 < s) (hy : 0 ≤ y) (b : ℝ) :
    (∫ z, initial b (y-z) ∂noise s) =
      y+b + exp (-(s⁻¹*(y+s))) * (s-b) := by
  have mb : Measurable (initial b) :=
    Measurable.indicator (by fun_prop) measurableSet_Ici
  rw [noise_integral hs (show Measurable (fun z => initial b (y-z))
    from mb.comp (measurable_const.sub measurable_id))]
  have e : (fun t => pdf s t * initial b (y-(t-s))) =
      (Iic (y+s)).indicator (fun t => pdf s t*(y-(t-s)+b)) := by
    funext t
    rcases le_or_gt t (y+s) with a|a
    · rw [initial,cut_right (by linarith),indicator_of_mem (mem_Iic.mpr a)]
    · rw [initial,cut_left (by linarith),indicator_of_notMem (notMem_Iic.mpr a),mul_zero]
  rw [e,setIntegral_indicator measurableSet_Iic,Ici_inter_Iic,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : 0 ≤ y+s),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive hs y b t)
      ((show Continuous (fun t => pdf s t*(y-(t-s)+b)) by
          unfold pdf;fun_prop).intervalIntegrable _ _)]
  simp only [mul_zero,neg_zero,exp_zero]
  ring

theorem initial_int (hs : 0 < s) (b y : ℝ) :
    Integrable (fun z => cut (initial b) (y-z)) (noise s) := by
  have m : Measurable (initial b) := Measurable.indicator (by fun_prop) measurableSet_Ici
  rw [noise,integrable_map_measure
    (show Measurable (fun z => cut (initial b) (y-z)) from
      (m.indicator measurableSet_Ici).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (by fun_prop)]
  let := gap_prob hs
  refine (integrable_const (|y|+s+|b|)).mono' ?_ ?_
  · exact ((m.indicator measurableSet_Ici).comp
      (show Measurable (fun t => y-(t-s)) by fun_prop)).aestronglyMeasurable
  filter_upwards [gap_nonneg s] with t ht
  rw [Function.comp_apply,Real.norm_eq_abs]
  by_cases a : 0 ≤ y-(t-s)
  · rw [cut_right a,initial,cut_right a,abs_le]
    constructor <;> linarith [neg_le_abs b,le_abs_self b,le_abs_self y,abs_nonneg y]
  · rw [cut_left (lt_of_not_ge a),abs_zero]
    positivity

theorem initial_pull (hs : 0 < s) (hb : s ≤ b) (hq : 0 ≤ q) (y : ℝ) :
    0 ≤ pull (noise s) id q (initial b) y ∧
      pull (noise s) id q (initial b) y ≤ initial b y := by
  have b' := initial_bound (hs.trans_le hb) (le_refl b) (le_refl (1:ℝ))
  have e : cut (initial b) = initial b := by
    ext x;rcases le_or_gt 0 x with h|h <;> simp [initial,h]
  rw [pull,e]
  rcases le_or_gt 0 y with h|h
  · rw [cut_right h]
    have p : 0 ≤ (∫ z, initial b (y-id z) ∂noise s) := integral_nonneg fun _ => b'.nn _
    refine ⟨mul_nonneg (exp_pos _).le p,?_⟩
    refine (mul_le_of_le_one_left p (exp_le_one_iff.mpr (by nlinarith))).trans ?_
    simp only [id_eq,linear_eq hs h]
    rw [initial,cut_right h]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (exp_pos _).le (sub_nonpos.mpr hb))
  · simp [initial,h]

theorem guard_step (hs : 0 < s) (hb : s ≤ b) (hq : 0 ≤ q) (hf : Reward f)
    (i : Integrable (fun y => initial b y * f y)) :
    Integrable (fun y => initial b y * step s q f y) ∧
    (∫ y, initial b y * step s q f y) ≤ ∫ y, initial b y * f y := by
  let := noise_prob hs
  have b' := initial_bound (hs.trans_le hb) (le_refl b) (le_refl (1:ℝ))
  have mf : Measurable (cut (initial b)) := b'.meas.indicator measurableSet_Ici
  have m : Measurable (fun p : ℝ × ℝ => cut (initial b) (p.1-id p.2)) :=
    mf.comp (measurable_fst.sub (measurable_id.comp measurable_snd))
  have mp : Measurable (pull (noise s) id q (initial b)) :=
    ((show Measurable (fun y : ℝ => exp (-q*y)) by fun_prop).mul
      m.stronglyMeasurable.integral_prod_right'.measurable).indicator measurableSet_Ici
  have e (y : ℝ) := mul_le_mul_of_nonneg_right (initial_pull hs hb hq y).2 (hf.nn y)
  have ip : Integrable (fun y => pull (noise s) id q (initial b) y * f y) := by
    refine i.mono' (mp.mul hf.meas).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (initial_pull hs hb hq y).1 (hf.nn _))]
    exact e y
  obtain ⟨u,v⟩ := transpose measurable_id line_shift b'.meas hf.meas b'.nn hf.nn
    (initial_int hs b) ip
  exact ⟨u,v.trans_le (integral_mono ip i e)⟩

def safe (b : ℝ) (s q : ℕ → ℝ) (i n : ℕ) :=
  ∀ k, i ≤ k → k < i+n → 0 < s k ∧ s k ≤ b ∧ 0 ≤ q k

theorem safe.reward {s q : ℕ → ℝ} {i n : ℕ} (a : safe b s q i n) (hf : Reward f) :
    Reward (run s q f i n) :=
  run_reward (fun k l r => ⟨(a k l r).1,(a k l r).2.2⟩) hf

theorem guard_run {s q : ℕ → ℝ} {i n : ℕ} (a : safe b s q i n) (hf : Reward f)
    (j : Integrable (fun y => initial b y * f y)) :
    Integrable (fun y => initial b y * run s q f i n y) ∧
    (∫ y, initial b y * run s q f i n y) ≤ ∫ y, initial b y * f y := by
  induction n generalizing i with
  | zero => exact ⟨j,le_rfl⟩
  | succ n ih =>
    have e : safe b s q (i+1) n := fun k l r => a k (by omega) (by omega)
    obtain ⟨u,v⟩ := ih e
    obtain ⟨p,h,w⟩ := a i le_rfl (by omega)
    obtain ⟨g,d⟩ := guard_step p h w (e.reward hf) u
    exact ⟨g,d.trans v⟩

theorem initial_eq (b : ℝ) (f : ℝ → ℝ) :
    (fun y => initial b y * f y) = (Ici 0).indicator (fun y => (y+b)*f y) := by
  ext y
  by_cases a : 0 ≤ y <;> simp [initial,cut,a]

theorem guard {s q : ℕ → ℝ} {i n : ℕ} {σ : ℝ}
    (hσ : 0 < σ) (hσb : σ ≤ b) (a : safe b s q i n) (hf : Reward f)
    (j : IntegrableOn (fun y => (y+b)*f y) (Ici 0)) :
    IntegrableOn (fun y => (y+σ)*run s q f i n y) (Ici 0) ∧
    (∫ y in Ici 0, (y+σ)*run s q f i n y) ≤ ∫ y in Ici 0, (y+b)*f y := by
  have ip : Integrable (fun y => initial b y * f y) := by
    rwa [initial_eq,integrable_indicator_iff measurableSet_Ici]
  have z := guard_run a hf ip
  rw [initial_eq,initial_eq,integrable_indicator_iff measurableSet_Ici,
    integral_indicator measurableSet_Ici,integral_indicator measurableSet_Ici] at z
  have r := a.reward hf
  have e (y : ℝ) := mul_le_mul_of_nonneg_right (add_le_add_right hσb y) (r.nn y)
  have u : IntegrableOn (fun y => (y+σ)*run s q f i n y) (Ici 0) := by
    refine z.1.mono' ((measurable_id.add measurable_const).mul r.meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (add_nonneg hy hσ.le) (r.nn _))]
    exact e y
  exact ⟨u,(integral_mono u z.1 e).trans z.2⟩

#print axioms linear_eq
#print axioms initial_pull
#print axioms guard_step
#print axioms guard_run
#print axioms guard
end AiryODE.Bend
