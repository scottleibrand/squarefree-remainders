import Process
import Normalize

/-! Mass, continuity and common envelope for the two conditional samples. -/
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

structure Regular (g : Curve) (M : ℝ) : Prop where
  nn : ∀ x, 0 ≤ g x
  off : ∀ x ∉ Icc (0:ℝ) 1, g x = 0
  mass : (∫ x, g x) = 1
  top : IsGreatest (range g) M

lemma regular : ∀ᵐ ω ∂sticks, Regular (form ω) (Hooley.maximum ω) := by
  filter_upwards [Hooley.subset_sums] with ω h
  obtain ⟨_,_,_,n,o,m,_,t,_⟩ := h
  exact ⟨n,o,m,t⟩

lemma Regular.le {g : Curve} {M : ℝ} (h : Regular g M) (x : ℝ) : g x ≤ M :=
  h.top.2 (mem_range_self _)
lemma Regular.envelope {g : Curve} {M : ℝ} (h : Regular g M) (x : ℝ) : ‖g x‖ ≤ M :=
  (Real.norm_of_nonneg (h.nn x)).trans_le (h.le x)

def cov (x y : ℝ) := ∫ ω, form ω x * form ω y ∂sticks

lemma cross_meas (x y : ℝ) : Measurable (fun ω => form ω x * form ω y) :=
  ((ContinuousMap.measurable_eval x).comp form_meas).mul
    ((ContinuousMap.measurable_eval y).comp form_meas)

lemma cross_bound (x y : ℝ) :
    ∀ᵐ ω ∂sticks, ‖form ω x * form ω y‖ ≤ Hooley.maximum ω ^ 2 := by
  filter_upwards [regular] with ω h
  rw [norm_mul,sq]
  exact mul_le_mul (h.envelope _) (h.envelope _) (norm_nonneg _)
    ((norm_nonneg _).trans (h.envelope x))

lemma cross_int (x y : ℝ) : Integrable (fun ω => form ω x * form ω y) sticks :=
  Hooley.distribution.1.mono' (cross_meas _ _).aestronglyMeasurable (cross_bound x y)

lemma cov_board : Board fun z => cov z.1 z.2 := by
  constructor
  · refine continuous_of_dominated (F:=fun (z : Pt) ω => form ω z.1 * form ω z.2)
      (fun z => (cross_int _ _).1) (fun z => cross_bound _ _) Hooley.distribution.1 ?_
    filter_upwards with ω
    fun_prop
  intro z hz
  unfold cov
  apply integral_eq_zero_of_ae
  filter_upwards [regular] with ω h
  rw [mem_square] at hz
  by_cases u : z.1 ∈ Icc (0:ℝ) 1
  · simp [h.off _ (show z.2 ∉ Icc (0:ℝ) 1 from fun v => hz ⟨u,v⟩)]
  · simp [h.off _ u]

lemma cov_mass : (∫ z : Pt, cov z.1 z.2) = 1 := by
  let F (ω : Path) (z : Pt) := form ω z.1 * form ω z.2
  have hm : Measurable (Function.uncurry F) := by
    have he := (continuous_eval (F:=Curve)).measurable
    exact (he.comp ((form_meas.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).mul
      (he.comp ((form_meas.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  have i : ∀ᵐ ω ∂sticks, Integrable (F ω) ∧ (∫ z, F ω z) = 1 ∧ (∫ z, ‖F ω z‖) = 1 := by
    filter_upwards [regular] with ω h
    have hb : Board (F ω) := by
      refine ⟨by unfold F; fun_prop,fun z hz => ?_⟩
      rw [mem_square] at hz
      by_cases u : z.1 ∈ Icc (0:ℝ) 1
      · simp [F,h.off _ (show z.2 ∉ Icc (0:ℝ) 1 from fun v => hz ⟨u,v⟩)]
      · simp [F,h.off _ u]
    have e : (∫ z, F ω z) = 1 := by
      unfold F
      rw [Measure.volume_eq_prod,integral_prod_mul,h.mass,one_mul]
    have n (z : Pt) : ‖F ω z‖ = F ω z :=
      Real.norm_of_nonneg (mul_nonneg (h.nn _) (h.nn _))
    exact ⟨hb.integrable,e,by simp_rw [n]; exact e⟩
  have hi : Integrable (Function.uncurry F) (sticks.prod volume) :=
    (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨i.mono (fun _ e => e.1),(integrable_const (1:ℝ)).congr (i.mono fun _ e => e.2.2.symm)⟩
  change (∫ z, ∫ ω, F ω z ∂sticks) = 1
  rw [← integral_integral_swap hi,integral_congr_ae (i.mono fun _ h => h.2.1)]
  simp

lemma scaled_int {s : ℝ} (x y : ℝ) :
    Integrable (fun ω => (state s ω).2 x * (state s ω).2 y) sticks := by
  change Integrable (fun ω => form ω (x/s)/s * (form ω (y/s)/s)) sticks
  simp_rw [div_mul_div_comm]
  exact (cross_int _ _).div_const _

lemma scaled_cov {s : ℝ} (x y : ℝ) :
    (∫ ω, (state s ω).2 x * (state s ω).2 y ∂sticks) = cov (x/s) (y/s)/s^2 := by
  change (∫ ω, form ω (x/s)/s * (form ω (y/s)/s) ∂sticks) = _
  simp_rw [div_mul_div_comm]
  rw [integral_div,sq,cov]

#print axioms cov_mass
end Peaks
