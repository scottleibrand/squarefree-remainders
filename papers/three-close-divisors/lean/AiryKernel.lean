import AiryModels
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Relate the L²-valued operator to the literal killed scalar kernel,
including choice of representatives and integrability of the average. -/
noncomputable section
open Real Set MeasureTheory
open scoped RealInnerProductSpace
namespace AiryODE

variable {ρ : Measure ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]
  {Z : Ω → ℝ} {f : ℝ → ℝ}

omit [ρ.InnerRegularCompactLTTop] in
theorem shifted_integrable (mz : Measurable Z)
    (p : ∀ t, MeasurePreserving (fun x => x+Z t) ρ ρ)
    (mf : Measurable f) (i : Integrable f ρ) :
    Integrable (fun q : Ω × ℝ => f (q.2+Z q.1)) (μ.prod ρ) := by
  have me : Measurable (fun q : Ω × ℝ => f (q.2+Z q.1)) :=
    mf.comp (measurable_snd.add (mz.comp measurable_fst))
  rw [integrable_prod_iff me.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall (fun t => (p t).integrable_comp_of_integrable i),?_⟩
  have e (t : Ω) : (∫ x, ‖f (x+Z t)‖ ∂ρ) = ∫ x, ‖f x‖ ∂ρ :=
    (p t).integral_comp (Homeomorph.addRight _).measurableEmbedding (fun x => ‖f x‖)
  simp_rw [e]
  exact integrable_const _

omit [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] in
theorem set_pair {s : Set ℝ} (ms : MeasurableSet s) (u : Space ρ) :
    pair (s.indicator fun _ => (1:ℝ)) u = ∫ x in s, u x ∂ρ := by
  rw [pair,← integral_indicator ms]
  apply integral_congr_ae
  filter_upwards with x
  by_cases e : x ∈ s <;> simp [e]

omit [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] in
theorem lp_local (u : Space ρ) (s : Set ℝ) (ms : MeasurableSet s) (hs : ρ s < ⊤) :
    IntegrableOn u s ρ := by
  rw [← integrable_indicator_iff ms]
  have e : s.indicator u = (s.indicator fun _ => (1:ℝ))*⇑u := by
    funext x
    by_cases a : x ∈ s <;> simp [a]
  rw [e]
  exact (memLp_indicator_const 2 ms.nullMeasurableSet (1:ℝ) (Or.inr hs.ne)).integrable_mul
    (Lp.memLp u)

theorem avg_ae (hz : Integrable Z μ) (mz : Measurable Z)
    (p : ∀ t, MeasurePreserving (fun x => x+Z t) ρ ρ)
    (u : Space ρ) (eq : ⇑u =ᵐ[ρ] f) (mf : Measurable f) (i : Integrable f ρ) :
    ⇑(avg hz p u) =ᵐ[ρ] fun x => ∫ t, f (x+Z t) ∂μ := by
  have j := shifted_integrable (μ := μ) mz p mf i
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (lp_local _)
    (fun _ _ _ => j.integral_prod_right.integrableOn)
  intro s ms fs
  let a := s.indicator (fun _ => (1:ℝ))
  have ha : MemLp a 2 ρ := memLp_indicator_const 2 ms.nullMeasurableSet _ (Or.inr fs.ne)
  rw [← set_pair ms,← inner_pair ha]
  change ⟪ha.toLp a,∫ t, shift (p t) u ∂μ⟫ = _
  rw [← integral_inner (shift_int hz p u)]
  have e (t : Ω) : ⟪ha.toLp a,shift (p t) u⟫ =
      ∫ x, s.indicator (fun y => f (y+Z t)) x ∂ρ := by
    rw [inner_pair ha,set_pair ms,integral_indicator ms]
    apply setIntegral_congr_ae ms
    filter_upwards [Lp.coeFn_compMeasurePreserving u (p t),
      (p t).quasiMeasurePreserving.ae eq] with x hx hx'
    intro _
    change (Lp.compMeasurePreserving _ (p t) u) x = _
    rw [hx,Function.comp_apply,hx']
  let b := fun t x => s.indicator (fun y => f (y+Z t)) x
  have m : Integrable (Function.uncurry b) (μ.prod ρ) := by
    have y : Function.uncurry b = (Prod.snd ⁻¹' s).indicator
        (fun q : Ω × ℝ => f (q.2+Z q.1)) := by
      funext x
      by_cases a : x.2 ∈ s <;> simp [Function.uncurry,b,a]
    rw [y]
    exact j.indicator (measurable_snd ms)
  simp_rw [e]
  rw [integral_integral_swap (f := b) m,← integral_indicator ms]
  apply integral_congr_ae
  filter_upwards with x
  by_cases w : x ∈ s <;> simp [b,w]

#print axioms avg_ae
end AiryODE

namespace AiryODE
variable {ρ : Measure ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]
  {l b A M h : ℝ}

/-- A killed, unnormalized arrival at y. -/
def arrival (d : ℝ) (f : ℝ → ℝ) (y : ℝ) := exp (-d*y)*cut f y

/-- The scalar operator with both endpoint conventions made explicit. -/
def kernel (μ : Measure Ω) (Z : Ω → ℝ) (d : ℝ) (f : ℝ → ℝ) :=
  cut (fun x => ∫ t, arrival d f (x+Z t) ∂μ)

theorem arrival_meas (d : ℝ) {f : ℝ → ℝ} (mf : Measurable f) : Measurable (arrival d f) :=
  (show Continuous (fun x => exp (-d*x)) by fun_prop).measurable.mul
    (mf.indicator measurableSet_Ici)

theorem raw_ae (grid : Grid ρ) (j : Step ρ μ l b A M) (hh : 0 < h)
    (v : Space ρ) {f : ℝ → ℝ} (mf : Measurable f) (eq : ⇑v =ᵐ[ρ] f) :
    ⇑(j.raw hh v) =ᵐ[ρ] kernel μ j.Z (j.charge h) f := by
  let d := j.charge h
  have dp : 0 < d := j.charge_pos hh
  have a : maskFn d v =ᵐ[ρ] arrival d f := by
    filter_upwards [eq] with x hx
    rcases le_or_gt 0 x with p|p <;> simp [maskFn,arrival,p,hx]
  have b := avg_ae j.law.i j.meas j.preserves (mask dp.le v)
    ((mask_ae dp.le v).trans a) (arrival_meas _ mf) ((maskL1 grid dp v).congr a)
  filter_upwards [b,mask_ae (le_refl (0:ℝ)) (avg j.law.i j.preserves (mask dp.le v))]
    with x q e
  change mask (le_refl (0:ℝ)) (avg j.law.i j.preserves (mask dp.le v)) x = kernel μ j.Z d f x
  rw [e,maskFn,kernel]
  rcases le_or_gt 0 x with p|p <;> simp [p,q]

#print axioms raw_ae
end AiryODE
