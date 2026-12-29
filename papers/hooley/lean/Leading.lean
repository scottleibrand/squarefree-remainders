import Divisors

/-! Conditional theorem. Arithmetic and coupling inputs are explicit. -/
noncomputable section
open MeasureTheory Filter Topology
namespace DeltaLimit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def rescale (x : ℕ → ℕ) (i : ℕ) := (Real.log (x i))⁻¹

/-- This formulation only needs a coupling at each *fixed* frequency. -/
structure Sampling (μ : Measure Ω) (ρ : ℕ → ℝ) (x : ℕ → ℕ)
    (P : Ω × ℝ → ℂ) (H : Ω → ℝ) where
  N : ℕ → Ω → ℕ
  tilt : ∀ i, Tilt μ (N i) ρ (x i)
  size : ∀ i, 0 < Real.log (x i)
  grows : Tendsto x atTop atTop
  measurable : Measurable P
  unit : ∀ z, ‖P z‖ ≤ 1
  point : ∀ u, ∀ᵐ ω ∂μ, Tendsto (fun i => phi (N i ω) (rescale x i) u)
    atTop (𝓝 (P (ω,u)))
  maximum : ∀ᵐ ω ∂μ, IsLUB (insert 0 (Set.range (invert (fun u => P (ω,u))))) (H ω)
  measH : Measurable H
  nnH : 0 ≤ᵐ[μ] H

def PairEstimate (ρ : ℕ → ℝ) (x : ℕ → ℕ) :=
  ∀ B : ℝ, 0 < B → ∃ c : ℝ, 0 ≤ c ∧ ∀ (i : ℕ) (u v : ℝ),
    |u * rescale x i| ≤ B → |v * rescale x i| ≤ B →
    (∑ n ∈ Finset.Icc 1 (x i), weight ρ n *
      (‖phi n (rescale x i) u‖ * ‖phi n (rescale x i) v‖)) / total ρ (x i)
        ≤ c * kernel (u,v)

variable {ρ : ℕ → ℝ} {x : ℕ → ℕ} {P : Ω × ℝ → ℂ} {H : Ω → ℝ}
variable (s : Sampling μ ρ x P H)
include s

omit [IsProbabilityMeasure μ] in
lemma smallScale : Tendsto (rescale x) atTop (𝓝 0) := by
  exact (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp s.grows)).inv_tendsto_atTop

omit s [IsProbabilityMeasure μ] in
private lemma jointPhi (L : ℝ) : Measurable (fun z : ℕ × ℝ => phi z.1 L z.2) := by
  apply measurable_from_prod_countable_right
  intro n
  change Measurable (phi n L)
  apply Continuous.measurable
  unfold phi phase wave
  fun_prop

omit s [IsProbabilityMeasure μ] in
private lemma compMeas {f : ℕ × ℝ → ℂ} (hf : Measurable f) {N : Ω → ℕ} (hm : Measurable N) :
    Measurable (fun z : Ω × ℝ => f (N z.1,z.2)) :=
  hf.comp ((hm.comp measurable_fst).prodMk measurable_snd)

omit s [IsProbabilityMeasure μ] in
private lemma jmeas {L : ℝ} {N : Ω → ℕ} (hm : Measurable N) :
    Measurable (fun z : Ω × ℝ => phi (N z.1) L z.2) :=
  compMeas (jointPhi L) hm

theorem build {d : ℝ} (A : Cut d) (est : PairEstimate ρ x) :
    Nonempty (Input μ (fun i ω => cloud (s.N i ω) (s.size i)) H (rescale x) d) := by
  obtain ⟨c,hc,he⟩ := est A.B A.pos
  let X (i : ℕ) (z : Ω × ℝ) := phi (s.N i z.1) (rescale x i) z.2 * A.J (z.2 * rescale x i)
  have mx (i) : Measurable (X i) :=
    (jmeas (L := rescale x i) (s.tilt i).meas).mul
      (A.ct.measurable.comp (measurable_snd.mul_const _))
  have unit (i z) : ‖X i z‖ ≤ ‖phi (s.N i z.1) (rescale x i) z.2‖ := by
    unfold X
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (A.unit _)
  have point (u) : ∀ᵐ ω ∂μ, Tendsto (fun i => X i (ω,u)) atTop (𝓝 (P (ω,u))) := by
    have h := (A.ct.tendsto _).comp ((smallScale s).const_mul u)
    rw [mul_zero,A.one] at h
    filter_upwards [s.point u] with ω hω
    simpa only [X, Function.comp_def, mul_one] using hω.mul h
  have bd (i) : Band μ (fun p => c * kernel p) (amp (X i)) := by
    refine ⟨(mx i).norm, fun _ => norm_nonneg _, fun z =>
      (unit i z).trans (phi_unit _ _ _), ?_⟩
    rintro ⟨u,v⟩
    have nn : 0 ≤ c * kernel (u,v) := by unfold kernel; positivity
    by_cases hu : |u * rescale x i| ≤ A.B
    · by_cases hv : |v * rescale x i| ≤ A.B
      · let g (n : ℕ) := ‖phi n (rescale x i) u‖ * ‖phi n (rescale x i) v‖
        have e := he i u v hu hv
        have heq := (s.tilt i).expectation g
        have hle (ω) : pair (amp (X i)) (ω,u,v) ≤ g (s.N i ω) :=
          mul_le_mul (unit i (ω,u)) (unit i (ω,v)) (norm_nonneg _) (norm_nonneg _)
        have hi : Integrable (fun ω => pair (amp (X i)) (ω,u,v)) μ := by
          refine ((s.tilt i).finite g).mono'
            ((Band.measurablePair (mx i).norm).comp
              (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
          filter_upwards with ω
          rw [Real.norm_of_nonneg (show 0 ≤ pair (amp (X i)) (ω,u,v)
            from mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact hle ω
        exact (integral_mono hi ((s.tilt i).finite g) hle).trans (heq.le.trans e)
      · simpa [avg, pair, amp, X, A.support _ (lt_of_not_ge hv)] using nn
    · simpa [avg, pair, amp, X, A.support _ (lt_of_not_ge hu)] using nn
  let S : Spectra μ := ⟨X,P,mx,s.measurable,_,kernel_int.const_mul c,bd,s.unit,point⟩
  exact ⟨⟨invert A.J, A.noise, A.tail, S, fun i => Eventually.of_forall
    fun ω y => smooth_formula A (s.size i) (s.N i ω) y, s.maximum⟩⟩

omit s in
theorem peak_finite {d : ℝ} {C : ℕ → Ω → Cloud} {l : ℕ → ℝ}
    (A : Input μ C H l d) (hm : Measurable H) (hn : 0 ≤ᵐ[μ] H) : sqInt μ H := by
  have b := A.spec.limitBand
  refine (b.sq A.spec.int).mono' (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [A.maximum, hn] with ω hg h0
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ h0
  apply hg.2
  rintro z (rfl|⟨y,rfl⟩)
  · exact integral_nonneg fun u => b.nn _
  unfold invert
  refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  simp only [norm_mul, phase, wave_one, one_mul]
  exact le_rfl

/-- Limit for actual divisor counts. It remains to supply the hypotheses. -/
theorem leading {a w : ℝ} (hw : 0 < w)
    (main : Tendsto (fun i => total ρ (x i) / ((x i:ℝ)*(Real.log (x i))^3)) atTop (𝓝 a))
    (est : PairEstimate ρ x) (cuts : ∀ d : ℝ, 0 < d → d < 1 → Nonempty (Cut d)) :
    Tendsto (fun i => target ρ (x i) w / ((x i:ℝ)*Real.log (x i))) atTop
      (𝓝 (a * (w^2 * second μ H))) := by
  let C := fun i ω => cloud (s.N i ω) (s.size i)
  have aux (d : ℝ) (hd : 0 < d) (hd1 : d < 1) :
      Nonempty (Input μ C H (rescale x) d) := by
    obtain ⟨A⟩ := cuts d hd hd1
    exact build s A est
  obtain ⟨A⟩ := aux (1/2) (by norm_num) (by norm_num)
  have lim := spectral_limit hw.le (fun n => inv_pos.mpr (s.size n)) (smallScale s)
    s.nnH (peak_finite A s.measH s.nnH)
    (fun i => (s.tilt i).finite (fun n => (cloud n (s.size i)).peak w ^ 2)) aux
  exact (main.mul lim).congr' (Eventually.of_forall
    fun i => normalization (s.tilt i) (s.size i) w)
end DeltaLimit
