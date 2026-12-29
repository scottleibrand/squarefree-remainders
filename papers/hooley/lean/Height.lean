import Coupling

noncomputable section
open MeasureTheory Filter Topology Set
namespace DeltaLimit

def height (p : ℕ → ℝ) := max 0 (⨆ q : ℚ, invert (bits p) q)

private lemma cmp {α : Type*} [MeasurableSpace α] {F : ℝ → ℝ → ℂ}
    (h : Continuous (fun z : ℝ × ℝ => F z.1 z.2)) {g : α → ℝ} (hg : Measurable g) :
    Measurable (fun z : α × ℝ => F z.2 (g z.1)) :=
  h.measurable.comp (measurable_snd.prodMk (hg.comp measurable_fst))

private lemma sectionMeas {F : ℝ → ℂ}
    (h : Measurable (fun z : ℝ × ℝ => F z.2)) : Measurable F :=
  h.comp ((measurable_const (a := (0:ℝ))).prodMk measurable_id)

private lemma mlim {α : Type*} [MeasurableSpace α] {X : ℕ → α → ℂ} {F : α → ℂ}
    (m : ∀ i, Measurable (X i)) (t : ∀ z, Tendsto (fun i => X i z) atTop (𝓝 (F z))) :
    Measurable F := measurable_of_tendsto_metrizable m (tendsto_pi_nhds.mpr t)

private lemma mprod {α : Type*} [MeasurableSpace α] (X : ℕ → α → ℂ)
    (m : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (fun z => ∏ i ∈ Finset.range n, X i z) :=
  Finset.measurable_prod _ (fun i _ => m i)

private lemma bit_ct : Continuous (fun z : ℝ × ℝ => bit z.1 z.2) := by
  unfold bit phase wave
  fun_prop

set_option maxHeartbeats 1000000 in
lemma measurable_bits {Ω : Type*} [MeasurableSpace Ω] {p : Ω → ℕ → ℝ}
    (mp : ∀ j, Measurable (fun ω => p ω j)) (hp : ∀ ω, HasSum (p ω) 1) :
    Measurable (fun z : Ω × ℝ => bits (p z.1) z.2) := by
  let Y := fun (i : ℕ) (z : Ω × ℝ) => bit z.2 (p z.1 i)
  have my : ∀ i, Measurable (Y i) := fun i => cmp (α := Ω) (F := bit) (g := fun ω => p ω i) bit_ct (mp i)
  exact mlim (mprod Y my) (fun z => bits_limit (hp z.1) z.2)

lemma measurable_height {Ω : Type*} [MeasurableSpace Ω] {p : Ω → ℕ → ℝ}
    (mp : ∀ j, Measurable (fun ω => p ω j)) (hp : ∀ ω, HasSum (p ω) 1) :
    Measurable (fun ω => height (p ω)) := by
  apply measurable_const.max
  apply Measurable.iSup
  intro q
  have hc : Continuous (phase q) := by unfold phase wave; fun_prop
  exact Complex.measurable_re.comp (StronglyMeasurable.integral_prod_right
    (f := fun ω u => phase q u * bits (p ω) u)
    ((hc.measurable.comp measurable_snd).mul
      (measurable_bits mp hp)).stronglyMeasurable).measurable

lemma invBound (F : ℝ → ℂ) (y : ℝ) : invert F y ≤ ∫ u, ‖F u‖ := by
  unfold invert
  refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  simp only [norm_mul,phase,wave_one,one_mul]
  exact le_rfl

lemma invCont {F : ℝ → ℂ} (hf : Measurable F) : Continuous (invert F) := by
  by_cases h : Integrable F
  · have hc : Continuous (FourierTransform.fourier F) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ h
    have id : invert F = fun y => (FourierTransform.fourier F (-y)).re := by
      funext y
      rw [Real.fourier_real_eq_integral_exp_smul]
      apply congrArg Complex.re
      apply integral_congr_ae
      filter_upwards with u
      unfold phase wave
      rw [smul_eq_mul]
      congr 2
      push_cast
      ring
    rw [id]
    exact Complex.continuous_re.comp (hc.comp continuous_neg)
  have id : invert F = fun _ => 0 := by
    funext y
    have bad : ¬ Integrable (fun u => phase y u * F u) := by
      intro hy
      apply h
      apply hy.mono hf.aestronglyMeasurable
      filter_upwards with u
      rw [norm_mul,phase,wave_one,one_mul]
    rw [invert,integral_undef bad,Complex.zero_re]
  rw [id]
  exact continuous_const

lemma height_spec {p : ℕ → ℝ} (hp : HasSum p 1) :
    IsLUB (insert 0 (range (invert (bits p)))) (height p) := by
  have hm : Measurable (bits p) :=
    sectionMeas (measurable_bits (p := fun _ : ℝ => p) (fun _ => measurable_const)
      (fun _ => hp))
  have b : BddAbove (range (fun q : ℚ => invert (bits p) q)) :=
    ⟨_,by rintro t ⟨q,rfl⟩; exact invBound _ _⟩
  constructor
  · rintro z (rfl | ⟨y,rfl⟩)
    · exact le_max_left _ _
    apply Rat.denseRange_cast.induction_on (p := fun y : ℝ => invert (bits p) y ≤ height p)
      y (isClosed_le (invCont hm) continuous_const)
    exact fun q => (le_ciSup b q).trans (le_max_right _ _)
  · intro a ha
    exact max_le (ha (mem_insert _ _)) (ciSup_le fun q =>
      ha (mem_insert_of_mem _ (mem_range_self _)))

theorem fixedWidth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : ℕ → ℝ} {x : ℕ → ℕ} {N : ℕ → Ω → ℕ} {p : Ω → ℕ → ℝ}
    (tilt : ∀ i, Tilt μ (N i) ρ (x i))
    (size : ∀ i, 0 < Real.log (x i)) (grows : Tendsto x atTop atTop)
    (mp : ∀ j, Measurable (fun ω => p ω j)) (hp : ∀ ω, HasSum (p ω) 1)
    (alignment : ∀ᵐ ω ∂μ, Nonempty (Aligned (fun i => N i ω) (rescale x) (p ω)))
    {a w : ℝ} (hw : 0 < w)
    (main : Tendsto (fun i => total ρ (x i) / ((x i:ℝ)*(Real.log (x i))^3)) atTop (𝓝 a))
    (est : PairEstimate ρ x) :
    sqInt μ (fun ω => height (p ω)) ∧
    Tendsto (fun i => target ρ (x i) w / ((x i:ℝ)*Real.log (x i))) atTop
      (𝓝 (a * (w^2 * second μ (fun ω => height (p ω))))) :=
  partition_transfer tilt size grows alignment (measurable_bits mp hp)
    (Eventually.of_forall fun ω => height_spec (hp ω)) (measurable_height mp hp)
    (Eventually.of_forall fun _ => le_max_left _ _) hw main est
end DeltaLimit
