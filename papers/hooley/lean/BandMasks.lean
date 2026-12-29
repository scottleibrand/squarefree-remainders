import ProfileBand
import FiniteBand

/-! A two-parameter error for sharp truncation. The band radius R tends to
infinity, and inside each fixed R the logarithmic scale tends to infinity.
Dominated convergence for the kernel itself works even in the product filter. -/
open Filter Topology MeasureTheory Set DeltaOrder
noncomputable section
namespace DeltaLimit.Width

abbrev bands : Filter (ℝ × ℕ) := (atTop : Filter ℝ).curry (atTop : Filter ℕ)
abbrev both : Filter (ℝ × ℕ) := (atTop : Filter ℝ) ×ˢ (atTop : Filter ℕ)

lemma largeLog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma admissible {B : ℝ} (hb : 0 < B) :
    ∀ᶠ q in bands, 0 < Real.log q.2 ∧ q.1 ≤ B * Real.log q.2 := by
  rw [eventually_curry_iff]
  refine Eventually.of_forall fun R => ?_
  filter_upwards [largeLog.eventually (eventually_gt_atTop 0),
    largeLog.eventually (eventually_ge_atTop (R/B))] with x hx hr
  exact ⟨hx,(div_le_iff₀' hb).mp hr⟩

def mask (R u : ℝ) := (Icc (-R) R).indicator (fun _ => (1:ℂ)) u

lemma mask_on {R u : ℝ} (h : |u| ≤ R) : mask R u = 1 :=
  indicator_of_mem (show u ∈ Icc (-R) R from abs_le.mp h) (fun _ => (1:ℂ))
lemma mask_off {R u : ℝ} (h : R < |u|) : mask R u = 0 :=
  indicator_of_notMem (show u ∉ Icc (-R) R from fun hu => h.not_ge (abs_le.mpr hu)) _
lemma mask_one (R u : ℝ) : ‖mask R u‖ ≤ 1 := by
  rcases le_or_gt |u| R with h|h
  · simp [mask_on h]
  · simp [mask_off h]
lemma mask_meas (R : ℝ) : Measurable (mask R) :=
  measurable_const.indicator measurableSet_Icc

lemma isMasked (R : ℝ) (x n : ℕ) (u : ℝ) :
    truncatePhi R x n u = phi n (Real.log x)⁻¹ u * mask R u := by
  simp [truncatePhi,mask,indicator]

variable {d : ℝ}

def wiggle (w L u : ℝ) := min 2 (|2*Real.pi*u| * |w*L⁻¹|)
def gap (A : Cut d) (w R L u : ℝ) : ℝ :=
  ‖A.J (u*L⁻¹) - mask R u‖ + wiggle w L u * ‖mask R u‖

lemma gap_nn (A : Cut d) (w R L u : ℝ) : 0 ≤ gap A w R L u := by
  unfold gap wiggle
  positivity

lemma gap_le (A : Cut d) (w R L u : ℝ) : gap A w R L u ≤ 4 := by
  have h := (norm_sub_le (A.J (u*L⁻¹)) (mask R u)).trans
    (add_le_add (A.unit _) (mask_one R u))
  have hw := mul_le_mul (show wiggle w L u ≤ 2 from min_le_left _ _) (mask_one R u)
    (norm_nonneg _) (by norm_num)
  unfold gap
  linarith

lemma gap_meas (A : Cut d) (w R L : ℝ) : Measurable (gap A w R L) := by
  have h := A.ct.measurable
  have hm := mask_meas R
  unfold gap wiggle
  fun_prop

lemma gap_off {A : Cut d} {R L u : ℝ} (w : ℝ) (hL : 0 < L) (hR : R ≤ A.B*L)
    (hu : A.B < |u * L⁻¹|) : gap A w R L u = 0 := by
  have h := hu
  rw [abs_mul,abs_of_pos (inv_pos.mpr hL),← div_eq_mul_inv] at h
  have h' := hR.trans_lt ((lt_div_iff₀ hL).mp h)
  simp [gap,A.support _ hu,mask_off h']

theorem gap_decay (A : Cut d) (w u : ℝ) :
    Tendsto (fun q : ℝ × ℕ => gap A w q.1 (Real.log q.2) u) both (𝓝 0) := by
  have ht : Tendsto (fun q : ℝ × ℕ => (Real.log q.2)⁻¹) both (𝓝 0) :=
    (largeLog.comp tendsto_snd).inv_tendsto_atTop
  have hm : Tendsto (fun q : ℝ × ℕ => mask q.1 u) both (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop |u|)] with q hq
    exact (mask_on hq).symm
  have hj := (A.ct.tendsto _).comp (ht.const_mul u)
  have hw : Tendsto (fun q : ℝ × ℕ => wiggle w (Real.log q.2) u) both (𝓝 0) := by
    simpa [wiggle] using (tendsto_const_nhds (x := (2:ℝ))).min
      ((ht.const_mul w).abs.const_mul |2*Real.pi*u|)
  simpa [gap,A.one,Function.comp_def] using ((hj.sub hm).norm.add (hw.mul hm.norm))

end DeltaLimit.Width
