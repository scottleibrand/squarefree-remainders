import Moments

/-! From expected products to mean-square Fourier error. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace DeltaLimit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
abbrev plane := (volume : Measure ℝ).prod (volume : Measure ℝ)
def pair (h : Ω × ℝ → ℝ) (z : Ω × (ℝ × ℝ)) := h (z.1,z.2.1)*h (z.1,z.2.2)
def avg (μ : Measure Ω) (h : Ω × ℝ → ℝ) (p : ℝ × ℝ) :=
  ∫ ω, pair h (ω,p) ∂μ
def mass (h : Ω × ℝ → ℝ) (ω : Ω) := ∫ u, h (ω,u)

structure Band (μ : Measure Ω) (K : ℝ × ℝ → ℝ) (h : Ω × ℝ → ℝ) : Prop where
  meas : Measurable h
  nn : ∀ x, 0 ≤ h x
  one : ∀ x, h x ≤ 1
  dom : ∀ p, avg μ h p ≤ K p

namespace Band
variable {K : ℝ × ℝ → ℝ} {h : Ω × ℝ → ℝ}

lemma measurablePair (hm : Measurable h) : Measurable (pair h) :=
  (hm.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (hm.comp (measurable_fst.prodMk measurable_snd.snd))

omit [IsProbabilityMeasure μ] in
lemma pair_nn (b : Band μ K h) (x) : 0 ≤ pair h x :=
  mul_nonneg (b.nn _) (b.nn _)

omit [IsProbabilityMeasure μ] in
lemma pair_one (b : Band μ K h) (x) : ‖pair h x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (b.pair_nn _)]
  exact (mul_le_mul (b.one _) (b.one _) (b.nn _) zero_le_one).trans_eq (one_mul _)

lemma slice (b : Band μ K h) (p) : Integrable (fun ω => pair h (ω,p)) μ :=
  (integrable_const (1:ℝ)).mono'
    ((measurablePair b.meas).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun _ => b.pair_one _)

lemma avg_meas (b : Band μ K h) : StronglyMeasurable (avg μ h) :=
  StronglyMeasurable.integral_prod_right
    (f := fun p ω => pair h (ω,p)) ((measurablePair b.meas).comp measurable_swap).stronglyMeasurable

omit [IsProbabilityMeasure μ] in
lemma avg_bound (b : Band μ K h) (p) : ‖avg μ h p‖ ≤ K p := by
  have h0 : 0 ≤ avg μ h p := integral_nonneg fun _ => b.pair_nn _
  rw [Real.norm_of_nonneg h0]
  exact b.dom p

lemma joint (b : Band μ K h) (hi : Integrable K plane) :
    Integrable (pair h) (μ.prod plane) := by
  rw [integrable_prod_iff' (measurablePair b.meas).aestronglyMeasurable]
  refine ⟨Eventually.of_forall b.slice, ?_⟩
  simp_rw [Real.norm_of_nonneg (b.pair_nn _)]
  exact hi.mono' b.avg_meas.aestronglyMeasurable (Eventually.of_forall b.avg_bound)

lemma sq (b : Band μ K h) (hi : Integrable K plane) : sqInt μ (mass h) := by
  apply (b.joint hi).integral_prod_left.congr
  filter_upwards with ω
  exact (integral_prod_mul (fun u => h (ω,u)) (fun v => h (ω,v))).trans (pow_two _).symm

lemma formula (b : Band μ K h) (hi : Integrable K plane) :
    second μ (mass h) = ∫ p, avg μ h p ∂plane := by
  unfold avg
  rw [← integral_prod_symm _ (b.joint hi), integral_prod _ (b.joint hi)]
  apply integral_congr_ae
  filter_upwards with ω
  exact (pow_two _).trans (integral_prod_mul (fun u => h (ω,u)) (fun v => h (ω,v))).symm

theorem vanishing {f : ℕ → Ω × ℝ → ℝ}
    (b : ∀ n, Band μ K (f n)) (hi : Integrable K plane)
    (conv : ∀ u, ∀ᵐ ω ∂μ, Tendsto (fun n => f n (ω,u)) atTop (𝓝 0)) :
    Tendsto (fun n => second μ (mass (f n))) atTop (𝓝 0) := by
  simp_rw [fun n => (b n).formula hi]
  have pt (p : ℝ × ℝ) : Tendsto (fun n => avg μ (f n) p) atTop (𝓝 0) := by
    have hp : ∀ᵐ ω ∂μ, Tendsto (fun n => pair (f n) (ω,p)) atTop (𝓝 0) := by
      filter_upwards [conv p.1, conv p.2] with ω hu hv
      simpa only [pair, mul_zero] using hu.mul hv
    simpa only [avg, integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ => (1:ℝ)) (fun n => ((b n).slice p).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun _ => (b n).pair_one _) hp
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    K (fun n => (b n).avg_meas.aestronglyMeasurable) hi
    (fun n => Eventually.of_forall (b n).avg_bound) (Eventually.of_forall pt)

lemma smaller (b : Band μ K h) {g : Ω × ℝ → ℝ} (mg : Measurable g)
    (ng : ∀ x, 0 ≤ g x) (hg : ∀ x, g x ≤ h x) : Band μ K g := by
  refine ⟨mg, ng, fun x => (hg x).trans (b.one x), fun p => ?_⟩
  have le (ω : Ω) : pair g (ω,p) ≤ pair h (ω,p) :=
    mul_le_mul (hg _) (hg _) (ng _) (b.nn _)
  have ig : Integrable (fun ω => pair g (ω,p)) μ := by
    refine (b.slice p).mono'
      ((measurablePair mg).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (show 0 ≤ pair g (ω,p) from mul_nonneg (ng _) (ng _))]
    exact le ω
  exact (integral_mono ig (b.slice p) le).trans (b.dom p)
lemma limit {f : ℕ → Ω × ℝ → ℝ}
    (b : ∀ n, Band μ K (f n)) (mh : Measurable h)
    (hn : ∀ x, 0 ≤ h x) (ho : ∀ x, h x ≤ 1)
    (conv : ∀ u, ∀ᵐ ω ∂μ, Tendsto (fun n => f n (ω,u)) atTop (𝓝 (h (ω,u)))) :
    Band μ K h := by
  refine ⟨mh, hn, ho, fun p => ?_⟩
  have hp : ∀ᵐ ω ∂μ, Tendsto (fun n => pair (f n) (ω,p)) atTop (𝓝 (pair h (ω,p))) := by
    filter_upwards [conv p.1, conv p.2] with ω hu hv
    exact hu.mul hv
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence
      (fun _ => (1:ℝ)) (fun n => ((b n).slice p).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun _ => (b n).pair_one _) hp)
      (Eventually.of_forall fun n => (b n).dom p)

lemma paths (b : Band μ K h) (hi : Integrable K plane) :
    ∀ᵐ ω ∂μ, Integrable (fun u => h (ω,u)) := by
  filter_upwards [(b.joint hi).prod_right_ae] with ω hw
  by_cases hz : ∀ᵐ u : ℝ, h (ω,u) = 0
  · exact integrable_zero _ _ _ |>.congr (EventuallyEq.symm hz)
  have ex : ∃ u, Integrable (fun v => h (ω,u) * h (ω,v)) ∧ h (ω,u) ≠ 0 := by
    by_contra bad
    apply hz
    filter_upwards [hw.prod_right_ae] with u hu
    exact by_contradiction fun ne => bad ⟨u, hu, ne⟩
  obtain ⟨u,hu,hne⟩ := ex
  apply (hu.const_mul (h (ω,u))⁻¹).congr
  filter_upwards with v
  simp [hne]

end Band
end DeltaLimit
