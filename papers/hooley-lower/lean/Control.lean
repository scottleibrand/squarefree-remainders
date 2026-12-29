import Largest
import Covariance

/-! Integrability and domination of quadratic tests, without bounded densities. -/
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

def moment := ∫ ω, Hooley.maximum ω ^ 2 ∂sticks

lemma moment_nn : 0 ≤ moment := integral_nonneg fun _ => sq_nonneg _

def peak (g : Curve) := max 0 (⨆ q : ℚ, g (q:ℝ))
@[fun_prop] lemma peak_m : Measurable peak :=
  measurable_const.max (Measurable.iSup (fun q : ℚ => ContinuousMap.measurable_eval (q:ℝ)))

def Box (g : Curve) (b : ℝ) := ∀ x, g x ∈ Icc (0:ℝ) b
variable {g : Curve} {b : ℝ}

lemma Box.nn (h : Box g b) : 0 ≤ b := (h 0).1.trans (h 0).2

lemma Box.shift (h : Box g b) (p : ℝ) : Box (Peaks.shift p g) b := by
  intro x
  rw [shift_eval]
  constructor <;> linarith [(h x).1,(h x).2,(h (x-p)).1,(h (x-p)).2]

lemma Box.upper (h : Box g b) : peak g ≤ b :=
  max_le h.nn (ciSup_le fun _ => (h _).2)

lemma Box.top (h : Box g b) (x : ℝ) : g x ≤ peak g := by
  have m : BddAbove (range fun q : ℚ => g (q:ℝ)) :=
    ⟨b,by rintro _ ⟨q,rfl⟩; exact (h _).2⟩
  apply Rat.denseRange_cast.induction_on (p:=fun t => g t ≤ peak g) x
    (isClosed_le g.continuous continuous_const)
  exact fun q => (le_ciSup m q).trans (le_max_right _ _)

lemma Box.to_peak (h : Box g b) : Box g (peak g) :=
  fun x => ⟨(h x).1,h.top x⟩

lemma Box.shift_lower (h : Box g b) (p : ℝ) : peak g ≤ 2*peak (Peaks.shift p g) := by
  apply Box.upper
  intro x
  have v := (h.shift p).top x
  rw [shift_eval] at v
  exact ⟨(h x).1,by linarith [(h (x-p)).1]⟩

lemma Box.shift_disjoint (h : Box g b) {p s : ℝ} (supp : ∀ x ∉ Icc (0:ℝ) s, g x = 0) (gap : s < p) :
    2*peak (Peaks.shift p g) = peak g := by
  apply le_antisymm _ (h.shift_lower p)
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  apply Box.upper
  intro x
  refine ⟨(h.shift p x).1,?_⟩
  rw [shift_eval]
  rcases le_or_gt x s with a|a
  · rw [supp (x-p) (fun k => by linarith [k.1]),add_zero]
    gcongr
    exact h.top _
  rw [supp x (fun k => a.not_ge k.2),zero_add]
  exact div_le_div_of_nonneg_right (h.top _) (by norm_num)

variable {s : ℝ} {F : State → ℝ}

lemma state_box (hs : 0 < s) :
    ∀ᵐ ω ∂sticks, Box (state s ω).2 (Hooley.maximum ω/s) ∧
      (∀ x ∉ Icc (0:ℝ) s, (state s ω).2 x = 0) ∧
      peak (state s ω).2 = Hooley.maximum ω/s := by
  filter_upwards [regular] with ω h
  have l (x : ℝ) : (state s ω).2 x = form ω (x/s)/s := rfl
  have a : Box (state s ω).2 (Hooley.maximum ω/s) := fun x =>
    ⟨div_nonneg (h.nn _) hs.le,div_le_div_of_nonneg_right (h.le _) hs.le⟩
  refine ⟨a,fun x hx => ?_,le_antisymm a.upper ?_⟩
  · have e : x/s ∉ Icc (0:ℝ) 1 := by
      intro k
      exact hx ⟨by linarith [(le_div_iff₀ hs).mp k.1],(div_le_one hs).mp k.2⟩
    rw [l,h.off _ e,zero_div]
  obtain ⟨x,hx⟩ := h.top.1
  have k := a.top (x*s)
  rw [l,mul_div_cancel_right₀ _ hs.ne',hx] at k
  exact k

structure Safe (F : State → ℝ) : Prop where
  meas : Measurable F
  cap : ∀ z B, Box z.2 B → ‖F z‖ ≤ B^2

lemma Safe.beforeS (h : Safe F) (p : ℝ) : Safe (before p F) := by
  refine ⟨before_m measurable_const h.meas measurable_id,fun z B hz => ?_⟩
  unfold before
  split
  · exact h.cap _ _ (hz.shift _)
  rw [norm_zero]; exact sq_nonneg _

lemma Safe.join (h : Safe F) (p : ℝ) : Safe (fun z => F (put p z)) :=
  ⟨h.meas.comp (put_m measurable_const measurable_id),fun _ _ h' => h.cap _ _ (h'.shift _)⟩

lemma Safe.mask {A : Set State} (h : Safe F) (ha : MeasurableSet A) : Safe (A.indicator F) := by
  refine ⟨h.meas.indicator ha,fun z B hz => ?_⟩
  by_cases e : z ∈ A
  · rw [indicator_of_mem e]; exact h.cap _ _ hz
  rw [indicator_of_notMem e,norm_zero]; exact sq_nonneg _

lemma Safe.bound (h : Safe F) (hs : 0 < s) :
    ∀ᵐ ω ∂sticks, ‖F (state s ω)‖ ≤ Hooley.maximum ω^2/s^2 := by
  filter_upwards [state_box hs] with ω hz
  rw [←div_pow]
  exact h.cap _ _ hz.1

lemma Safe.integrable (h : Safe F) (hs : 0 < s) :
    Integrable (fun ω => F (state s ω)) sticks :=
  (Hooley.distribution.1.div_const _).mono' (h.meas.comp (state_m' s)).aestronglyMeasurable
    (h.bound hs)

lemma Safe.charge (h : Safe F) (hs : 0 < s) : ‖charge s F‖ ≤ s*moment := by
  have v := norm_integral_le_of_norm_le (Hooley.distribution.1.div_const _) (h.bound hs)
  rw [integral_div] at v
  rw [Peaks.charge,norm_mul,Real.norm_of_nonneg (pow_nonneg hs.le _)]
  apply le_trans (mul_le_mul_of_nonneg_left v (pow_nonneg hs.le _))
  unfold moment
  exact le_of_eq (by field_simp)

lemma safe_int {G : ℝ → State → ℝ} (hG : Measurable (Function.uncurry G))
    (hB : ∀ p ∈ Ioo (0:ℝ) s, Safe (G p)) :
    IntegrableOn (fun p => charge (s-p) (G p)) (Ioo (0:ℝ) s) := by
  have h : IntegrableOn (fun p : ℝ => (s-p)*moment) (Ioo (0:ℝ) s) :=
    (by fun_prop : Continuous (fun p : ℝ => (s-p)*moment)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  exact h.mono' (charge_m (measurable_const.sub measurable_id) hG).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun p hp =>
      (hB p hp).charge (sub_pos.mpr hp.2))

end Peaks
