import AiryPair
import Mathlib.MeasureTheory.Function.LpOrder

/-! Concrete positive bounded operators for one normalized killed step. -/
noncomputable section
open Real Set MeasureTheory
open scoped RealInnerProductSpace
namespace AiryODE

variable {ρ : Measure ℝ}

theorem nonneg_iff (v : Space ρ) : Nonneg v ↔ 0 ≤ v := Lp.coeFn_nonneg v

theorem pos_inner {u v : Space ρ} (hu : Nonneg u) (hv : Nonneg v) : 0 ≤ ⟪u,v⟫ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [hu,hv] with x a b
  rw [Real.inner_apply]
  exact mul_nonneg a b

theorem cut_mem (u : Space ρ) : MemLp (cut u) 2 ρ :=
  (Lp.memLp u).indicator measurableSet_Ici.nullMeasurableSet

def maskFn (d : ℝ) (u : Space ρ) (x : ℝ) := exp (-d*x) * cut u x

theorem mask_mem {d : ℝ} (hd : 0 ≤ d) (u : Space ρ) : MemLp (maskFn d u) 2 ρ := by
  apply (cut_mem u).of_le
  · exact (show Continuous (fun x => exp (-d*x)) by fun_prop).aestronglyMeasurable.mul
      (cut_mem u).aestronglyMeasurable
  filter_upwards with x
  rw [maskFn,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  rcases le_or_gt 0 x with hx|hx
  · exact mul_le_of_le_one_left (abs_nonneg _)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) hx))
  · simp [hx]

def maskLin {d : ℝ} (hd : 0 ≤ d) : Space ρ →ₗ[ℝ] Space ρ where
  toFun u := (mask_mem hd u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(mask_mem hd (u+v)).coeFn_toLp, Lp.coeFn_add u v,
      Lp.coeFn_add ((mask_mem hd u).toLp _) ((mask_mem hd v).toLp _),
      (mask_mem hd u).coeFn_toLp, (mask_mem hd v).coeFn_toLp] with x h a b e f
    rw [h,b,Pi.add_apply,e,f]
    rcases le_or_gt 0 x with hx|hx
    · rw [maskFn,maskFn,maskFn,cut_right hx,cut_right hx,cut_right hx,a,Pi.add_apply,mul_add]
    · simp [maskFn,hx]
  map_smul' c v := by
    change _ = c • (mask_mem hd v).toLp _
    apply Lp.ext
    filter_upwards [(mask_mem hd (c • v)).coeFn_toLp, Lp.coeFn_smul c v,
      Lp.coeFn_smul c ((mask_mem hd v).toLp _), (mask_mem hd v).coeFn_toLp] with x h a b e
    rw [h,b,Pi.smul_apply,e]
    rcases le_or_gt 0 x with hx|hx
    · simp [maskFn,hx,a]; ring
    · simp [maskFn,hx]

def mask {d : ℝ} (hd : 0 ≤ d) : Space ρ →L[ℝ] Space ρ :=
  (maskLin hd).mkContinuous 1 fun u => by
    rw [one_mul]
    apply norm_le_norm_of_abs_le_abs
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_abs (maskLin hd u), Lp.coeFn_abs u, (mask_mem hd u).coeFn_toLp]
      with x a b c
    rw [a,b]
    change |(mask_mem hd u).toLp _ x| ≤ _
    rw [c,maskFn,abs_mul,abs_of_pos (exp_pos _)]
    rcases le_or_gt 0 x with hx|hx
    · rw [cut_right hx]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) hx))
    · simp [hx]

theorem mask_ae {d : ℝ} (hd : 0 ≤ d) (u : Space ρ) :
    ⇑(mask hd u) =ᵐ[ρ] maskFn d u := (mask_mem hd u).coeFn_toLp

theorem mask_nonneg {d : ℝ} (hd : 0 ≤ d) {u : Space ρ} (hu : Nonneg u) :
    Nonneg (mask hd u) := by
  filter_upwards [mask_ae hd u,hu] with x a b
  rw [a,maskFn]
  rcases le_or_gt 0 x with hx|hx
  · rw [cut_right hx];exact mul_nonneg (exp_pos _).le b
  · simp [hx]

theorem mask_zero (u : Space ρ) : ‖mask (le_refl (0:ℝ)) u‖^2 = NoGap.killedSq u := by
  rw [NoGap.normIntegral, NoGap.killedSq, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards [mask_ae (le_refl (0:ℝ)) u] with x a
  rcases le_or_gt 0 x with hx|hx
  · rw [a,maskFn,cut_right hx,indicator_of_mem (show x ∈ Ici 0 from hx)]
    simp
  · rw [a,maskFn,cut_left hx,indicator_of_notMem (show x ∉ Ici 0 by simpa using hx)]
    simp

#print axioms mask_nonneg
#print axioms mask_zero

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]

def shift {z : ℝ} (p : MeasurePreserving (fun x => x+z) ρ ρ) : Space ρ →ₗᵢ[ℝ] Space ρ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ p

theorem shift_int (hz : Integrable Z μ)
    (p : ∀ t, MeasurePreserving (fun x => x+Z t) ρ ρ) (v : Space ρ) :
    Integrable (fun t => shift (p t) v) μ := by
  have a : (Lp.memLp v).toLp v = v := by
    exact Lp.ext (Lp.memLp v).coeFn_toLp
  have f := translation_integrable (Lp.memLp v) hz p
  change Integrable (fun t => shift (p t) ((Lp.memLp v).toLp v)) μ at f
  rwa [a] at f

def avgLin (hz : Integrable Z μ)
    (p : ∀ t, MeasurePreserving (fun x => x+Z t) ρ ρ) : Space ρ →ₗ[ℝ] Space ρ where
  toFun v := ∫ t, shift (p t) v ∂μ
  map_add' u v := by
    simp_rw [map_add]
    exact integral_add (shift_int hz p u) (shift_int hz p v)
  map_smul' c v := by
    simp_rw [map_smul]
    exact integral_smul c _

def avg (hz : Integrable Z μ)
    (p : ∀ t, MeasurePreserving (fun x => x+Z t) ρ ρ) : Space ρ →L[ℝ] Space ρ :=
  (avgLin hz p).mkContinuous 1 fun v => by
    change ‖∫ t, shift (p t) v ∂μ‖ ≤ _
    exact (norm_integral_le_integral_norm _).trans (by simp)

omit [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] in
theorem smul_nn {c : ℝ} (hc : 0 ≤ c) {v : Space ρ} (hv : Nonneg v) : Nonneg (c • v) := by
  filter_upwards [hv,Lp.coeFn_smul c v] with x h e
  rw [e,Pi.smul_apply,smul_eq_mul]
  exact mul_nonneg hc h

theorem avg_nonneg (hz : Integrable Z μ)
    (p : ∀ t, MeasurePreserving (fun x => x+Z t) ρ ρ) {v : Space ρ} (hv : Nonneg v) :
    Nonneg (avg hz p v) := by
  rw [nonneg_iff]
  change 0 ≤ ∫ t, shift (p t) v ∂μ
  let : IsOrderedModule ℝ (Space ρ) := IsOrderedModule.of_smul_nonneg
    fun _ hc _ h => (nonneg_iff _).mp (smul_nn hc ((nonneg_iff _).mpr h))
  apply integral_nonneg
  intro t
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [Lp.coeFn_compMeasurePreserving v (p t),
    (p t).quasiMeasurePreserving.ae hv] with x a b
  change 0 ≤ (Lp.compMeasurePreserving _ (p t) v) x
  rw [a]
  exact b

#print axioms avg_nonneg
end AiryODE

namespace AiryODE
variable {Ω : Type*} [MeasurableSpace Ω]
structure Step (ρ : Measure ℝ) (μ : Measure Ω) (l b A M : ℝ) where
  Z : Ω → ℝ
  meas : Measurable Z
  preserves : ∀ t, MeasurePreserving (fun x => x+Z t) ρ ρ
  a : ℝ
  law : Law μ Z a A M
  r : ℝ
  dil : r ∈ Icc l b
  pos : 0 < r

namespace Step
variable {ρ : Measure ℝ} {μ : Measure Ω} {l b A M h : ℝ}
  (j : Step ρ μ l b A M)

def charge (h : ℝ) := j.a*(j.r*h)^3/2
def k (h : ℝ) := cost j.a (j.r*h)
theorem charge_pos (hh : 0 < h) : 0 < j.charge h := by
  unfold charge; have := j.law.pos; have := j.pos; positivity

variable [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]

def raw (hh : 0 < h) : Space ρ →L[ℝ] Space ρ :=
  (mask (le_refl 0)).comp ((avg j.law.i j.preserves).comp (mask (j.charge_pos hh).le))

def op (hh : 0 < h) : Space ρ →L[ℝ] Space ρ :=
  exp (j.k h/2) • j.raw hh

theorem positive (hh : 0 < h) {v : Space ρ} (hv : Nonneg v) :
    Nonneg (j.op hh v) :=
  smul_nn (exp_pos _).le (mask_nonneg (le_refl 0)
    (avg_nonneg j.law.i j.preserves (mask_nonneg (j.charge_pos hh).le hv)))

theorem normalize (hh : 0 < h) (v : Space ρ) :
    ‖j.op hh v‖^2 = exp (j.k h) * ‖j.raw hh v‖^2 := by
  change ‖exp (j.k h/2) • j.raw hh v‖^2 = _
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (exp_pos _),mul_pow,sq (exp _),← exp_add,add_halves]

theorem raw_bound (hh : 0 < h) (v : Space ρ) :
    (1+j.k h)*‖j.raw hh v‖^2 ≤ ‖v‖^2 + err M (j.r*h)*‖v‖^2 := by
  have hs := mul_pos j.pos hh
  have z0 : ∀ x < 0, cut v x = 0 := fun _ hx => cut_left hx _
  have hv := charged_mem j.law.pos hs (cut_mem v) z0
  have e : mask (j.charge_pos hh).le v = hv.toLp _ := by
    apply Lp.ext
    filter_upwards [mask_ae (j.charge_pos hh).le v,hv.coeFn_toLp] with x a b
    rw [a,b,maskFn,chargedFn,charge]
    congr 2
    ring
  rw [raw,ContinuousLinearMap.comp_apply,mask_zero,ContinuousLinearMap.comp_apply,e]
  have w := upper_step j.law hs j.preserves (cut_mem v) z0
  have t : (∫ x, (cut v x)^2 ∂ρ) ≤ ‖v‖^2 := by
    rw [NoGap.normIntegral]
    apply integral_mono (cut_mem v).integrable_sq (Lp.memLp v).integrable_sq
    intro x
    rcases le_or_gt 0 x with hx|hx
    · exact (congrArg (fun a : ℝ => a^2) (cut_right hx v)).le
    · simp [hx,sq_nonneg]
  have hM := (integral_nonneg (fun x => pow_nonneg (abs_nonneg (j.Z x)) 3)).trans j.law.third
  have he : 0 ≤ err M (j.r*h) := by
    unfold err; have := neg_pos.mpr z_neg; positivity
  exact w.trans (add_le_add t (mul_le_mul_of_nonneg_left t he))

#print axioms positive
#print axioms raw_bound
end Step
end AiryODE
