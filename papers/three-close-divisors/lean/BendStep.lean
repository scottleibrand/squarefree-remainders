import BendLaw

/-! The scalar kernel on exponential gaps, its density and bounds on
measurable payoffs. All estimates are pointwise, including at height zero. -/
noncomputable section
open MeasureTheory Set Real
namespace AiryODE.Bend
variable {s d x : ℝ} {f g : ℝ → ℝ}

structure Reward (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ 1

theorem reward_one : Reward fun _ => (1:ℝ) :=
  ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl⟩

theorem reward_flag {S : Set ℝ} (m : MeasurableSet S) :
    Reward (S.indicator (fun _ => (1:ℝ))) := by
  refine ⟨measurable_const.indicator m,?_,?_⟩ <;> intro x <;>
    by_cases hx : x ∈ S <;> simp [hx]

theorem Reward.pay (hf : Reward f) (hd : 0 ≤ d) : Reward (arrival d f) := by
  refine ⟨arrival_meas d hf.meas,?_,?_⟩
  · intro y
    by_cases hy : 0 ≤ y
    · rw [arrival,cut_right hy]
      exact mul_nonneg (exp_pos _).le (hf.nn y)
    · simp [arrival,lt_of_not_ge hy]
  intro y
  by_cases hy : 0 ≤ y
  · rw [arrival,cut_right hy]
    exact (mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (by nlinarith : -d*y ≤ 0))
      (hf.nn y)).trans (by simpa using hf.le y)
  · simp [arrival,lt_of_not_ge hy]

theorem Reward.bound (hf : Reward f) (x : ℝ) : ‖f x‖ ≤ 1 := by
  rw [norm_eq_abs,abs_of_nonneg (hf.nn _)]
  exact hf.le x

theorem Reward.int {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Reward f) :
    Integrable f μ :=
  (integrable_const (1:ℝ)).mono' hf.meas.aestronglyMeasurable
    (Filter.Eventually.of_forall hf.bound)

def step (s d : ℝ) (f : ℝ → ℝ) := kernel (noise s) id d f

theorem step_eq (hs : 0 < s) (mf : Measurable f) (hx : 0 ≤ x) (d : ℝ) :
    step s d f x = ∫ t in Ici 0, pdf s t * arrival d f (x+(t-s)) := by
  rw [step,kernel,cut_right hx]
  exact noise_integral hs (f := fun t => arrival d f (x+t))
    ((arrival_meas _ mf).comp (measurable_const.add measurable_id))

theorem Reward.step (hf : Reward f) (hs : 0 < s) (hd : 0 ≤ d) :
    Reward (Bend.step s d f) := by
  let := noise_prob hs
  have g := hf.pay hd
  refine ⟨kernel_meas measurable_id _ hf.meas,?_,?_⟩
  · intro x
    rw [Bend.step,kernel]
    by_cases hx : 0 ≤ x
    · rw [cut_right hx]
      exact integral_nonneg (fun t => g.nn _)
    · rw [cut_left (lt_of_not_ge hx)]
  intro x
  rw [Bend.step,kernel]
  by_cases hx : 0 ≤ x
  · rw [cut_right hx]
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => g.nn (x+id t))
      (integrable_const (1:ℝ)) (Filter.Eventually.of_forall fun t => g.le (x+id t))).trans ?_
    simp
  · rw [cut_left (lt_of_not_ge hx)]
    exact zero_le_one

def transition (s x y : ℝ) := if x ≤ y+s then pdf s (y-x+s) else 0

theorem transition_nn (hs : 0 < s) (x y : ℝ) : 0 ≤ transition s x y := by
  unfold transition
  split
  · exact (pdf_pos hs _).le
  · exact le_rfl

theorem transition_meas (s : ℝ) : Measurable (Function.uncurry (transition s)) := by
  unfold Function.uncurry transition pdf
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
    (by fun_prop) measurable_const

theorem transition_eq (s x : ℝ) (g : ℝ → ℝ) :
    (∫ y, transition s x y * g y) = ∫ t in Ici 0, pdf s t * g (x+(t-s)) := by
  rw [← integral_add_right_eq_self (fun y => transition s x y * g y) (x-s),
    ← integral_indicator measurableSet_Ici]
  congr 1
  funext t
  unfold transition
  rw [show t+(x-s)-x+s=t by ring]
  by_cases h : 0 ≤ t
  · rw [ite_eq_left (by linarith),indicator_of_mem (mem_Ici.mpr h),show x+(t-s)=t+(x-s) by ring]
  · rw [ite_eq_right (by linarith),indicator_of_notMem (notMem_Ici.mpr (lt_of_not_ge h)),zero_mul]

theorem transition_mass (hs : 0 < s) (x : ℝ) : (∫ y, transition s x y) = 1 := by
  let := gap_prob hs
  have q := transition_eq s x (fun _ => 1)
  rw [← gap_integral hs] at q
  simpa using q

theorem step_density (hs : 0 < s) (mf : Measurable f) (hx : 0 ≤ x) (d : ℝ) :
    step s d f x = ∫ y in Ici 0, transition s x y * (exp (-d*y)*f y) := by
  rw [step_eq hs mf hx,← transition_eq,← integral_indicator measurableSet_Ici]
  congr 1
  funext y
  by_cases h : 0 ≤ y
  · rw [arrival,cut_right h,indicator_of_mem (mem_Ici.mpr h)]
  · simp [arrival,lt_of_not_ge h,h]

#print axioms Reward.step
#print axioms transition_mass
#print axioms step_density
end AiryODE.Bend

namespace AiryODE.Bend
variable {s d : ℝ} {w f : ℝ → ℝ}

def send (s : ℝ) (w : ℝ → ℝ) (y : ℝ) :=
  ∫ x in Ici 0, w x * transition s x y

theorem send_eq (s : ℝ) (w : ℝ → ℝ) (y : ℝ) :
    send s w y = ∫ x in Icc 0 (y+s), w x * pdf s (y-x+s) := by
  rw [send,← Ici_inter_Iic,← setIntegral_indicator measurableSet_Iic]
  congr 1
  funext x
  by_cases hx : x ≤ y+s <;> simp [hx,transition]

theorem joint_int (hs : 0 < s) (mw : Measurable w) (iw : IntegrableOn w (Ici 0)) :
    Integrable (fun p : ℝ × ℝ => w p.1 * transition s p.1 p.2)
      ((volume.restrict (Ici 0)).prod volume) := by
  have m : Measurable (fun p : ℝ × ℝ => w p.1 * transition s p.1 p.2) :=
    (mw.comp measurable_fst).mul (transition_meas s)
  rw [integrable_prod_iff m.aestronglyMeasurable]
  constructor
  · exact Filter.Eventually.of_forall fun x =>
      (integrable_of_integral_eq_one (transition_mass hs x)).const_mul (w x)
  · simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (transition_nn hs _ _),
      integral_const_mul,transition_mass hs,mul_one]
    exact iw.abs

theorem send_int (hs : 0 < s) (mw : Measurable w) (iw : IntegrableOn w (Ici 0)) :
    Integrable (send s w) volume := (joint_int hs mw iw).integral_prod_right

theorem transfer (hs : 0 < s) (mw : Measurable w) (iw : IntegrableOn w (Ici 0))
    (hd : 0 ≤ d) (hf : Reward f) :
    (∫ x in Ici 0, w x * step s d f x) =
      ∫ y in Ici 0, send s w y * (exp (-d*y)*f y) := by
  have f' := hf.pay hd
  have j : Integrable (Function.uncurry (fun x y =>
      w x * transition s x y * arrival d f y))
      ((volume.restrict (Ici 0)).prod volume) :=
    (joint_int hs mw iw).mul_bdd (f'.meas.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => f'.bound p.2)
  have key := integral_integral_swap j
  simp only [integral_mul_const] at key
  refine Eq.trans ?_ (key.trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ici
    intro x hx
    simp only [mul_assoc,integral_const_mul,transition_eq,step_eq hs hf.meas hx]
  rw [← integral_indicator measurableSet_Ici]
  congr 1
  funext y
  by_cases h : 0 ≤ y
  · rw [arrival,cut_right h,indicator_of_mem (mem_Ici.mpr h)]
    rfl
  · simp [arrival,lt_of_not_ge h,h]

#print axioms send_eq
#print axioms send_int
#print axioms transfer
end AiryODE.Bend
