import ProfileTests

/-! A specified limiting law for the same compact moment interface. -/
noncomputable section
open Filter Topology MeasureTheory
namespace DivisorProfile

theorem limit_by_approx {f : ℕ → ℝ} {c : ℝ}
    (h : ∀ e : ℝ, 0 < e → ∃ g : ℕ → ℝ, ∃ b : ℝ, Tendsto g atTop (𝓝 b) ∧
      |b - c| ≤ e ∧ ∀ᶠ x in atTop, |f x - g x| ≤ e) :
    Tendsto f atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨g,b,hg,hb,hf⟩ := h (ε/4) (by positivity)
  filter_upwards [hf,Metric.tendsto_nhds.mp hg (ε/4) (by positivity)] with x hx hy
  rw [Real.dist_eq] at hy ⊢
  have a := abs_le.mp hx
  have d := abs_le.mp hb
  have m := abs_lt.mp hy
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → Space}

lemma integral_dist {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) {e : ℝ}
    (h : ∀ᵐ ω ∂μ, |f ω - g ω| ≤ e) : |(∫ ω, f ω ∂μ) - (∫ ω, g ω ∂μ)| ≤ e := by
  rw [← integral_sub hf hg,← Real.norm_eq_abs]
  have ht := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun ω => f ω - g ω) (C:=e)
    (by simpa only [Real.norm_eq_abs] using h)
  simpa using ht

lemma test_integrable (hz : Measurable Z) {f : Space → ℝ} (hf : Continuous f) :
    Integrable (fun ω => f (Z ω)) μ := by
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound (hf.measurable.comp hz).aestronglyMeasurable C
    (Eventually.of_forall fun ω => h _ (Set.mem_univ _))

def ProfileLaw (μ : Measure Ω) (Z : Ω → Space) : Prop :=
  ∀ J : List ℕ, Tendsto (fun x => average x fun n => (J.map (moment x n)).prod) atTop
    (𝓝 (∫ ω, monoTest J (Z ω) ∂μ))

theorem continuous_to_law (hz : Measurable Z) (h : ProfileLaw μ Z)
    {f : Space → ℝ} (hf : Continuous f) :
    Tendsto (fun x => average x fun n => f (point x n)) atTop (𝓝 (∫ ω, f (Z ω) ∂μ)) := by
  let ok := fun g : Space → ℝ => Continuous g ∧
    Tendsto (fun x => average x fun n => g (point x n)) atTop (𝓝 (∫ ω, g (Z ω) ∂μ))
  have ho : LinearTest ok := by
    constructor
    · rintro g k ⟨gc,hg⟩ ⟨kc,hk⟩
      refine ⟨gc.add kc,?_⟩
      rw [integral_add (test_integrable hz gc) (test_integrable hz kc)]
      exact (hg.add hk).congr fun x => (average_add x _ _).symm
    · rintro r g ⟨gc,hg⟩
      refine ⟨continuous_const.mul gc,?_⟩
      rw [integral_const_mul]
      exact (hg.const_mul r).congr fun x => (average_mul x _ _).symm
  have hm : ∀ J, ok (monoTest J) := by
    intro J
    refine ⟨mono_cont J,(h J).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 2] with x hx
    exact average_congr fun n hn => (mono_eval (valid_of_mem hx hn) J).symm
  apply limit_by_approx
  intro ε hε
  obtain ⟨g,⟨gc,hg⟩,he⟩ := dense_tests ho hm hf hε
  refine ⟨_,_,hg,integral_dist (test_integrable hz gc) (test_integrable hz hf) ?_,?_⟩
  · exact Eventually.of_forall fun ω => by rw [abs_sub_comm]; exact he _
  filter_upwards [eventually_ge_atTop 1] with x hx
  exact average_dist hx fun n _ => he _

#print axioms continuous_to_law
end DivisorProfile
