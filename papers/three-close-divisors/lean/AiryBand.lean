import AiryRoad
import AiryCompact

/-! Pair a nonnegative vector against a scaled band. The reflected operator
pays the potential at the current point of the adjoint step. -/
noncomputable section
open Real Set MeasureTheory
open scoped RealInnerProductSpace
namespace AiryODE.Band

variable {ρ : Measure ℝ} {h K E : ℝ} (I J : Band)

def form (h K x : ℝ) := √h*bump K (I.coord (h*x))

@[fun_prop] theorem continuous_form (h K : ℝ) : Continuous (I.form h K) := by
  unfold form coord;fun_prop

theorem form_nn (hk : 0 < K) (h x : ℝ) : 0 ≤ I.form h K x :=
  mul_nonneg (sqrt_nonneg _) (bump_nonneg hk _)

theorem form_out {x : ℝ} (hx : 1 ≤ |I.coord (h*x)|) (K : ℝ) : I.form h K x = 0 := by
  rw [form,bump_out K hx,mul_zero]

theorem form_zero (hh : 0 < h) (K x : ℝ) (hx : x < 0) : I.form h K x = 0 := by
  apply I.form_out
  exact le_of_not_gt fun p => (mul_neg_of_pos_of_neg hh hx).not_ge (I.lower p.le)

theorem form_bdd (hk : 0 < K) (h x : ℝ) : |I.form h K x| ≤ √h*(1+K) := by
  rw [abs_of_nonneg (I.form_nn hk h x)]
  exact mul_le_mul_of_nonneg_left (bump_le hk _) (sqrt_nonneg _)

theorem form_mem [IsLocallyFiniteMeasure ρ] (hh : 0 < h) (hk : 0 < K) :
    MemLp (I.form h K) 2 ρ := by
  let U := Icc (0:ℝ) (I.height/h)
  apply (memLp_indicator_const (μ := ρ) (s := U) 2
    measurableSet_Icc.nullMeasurableSet (√h*(1+K))
    (Or.inr measure_Icc_lt_top.ne)).mono' (I.continuous_form h K).aestronglyMeasurable
  filter_upwards with x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx,Real.norm_eq_abs]
    exact I.form_bdd hk _ _
  · have y : 1 ≤ |I.coord (h*x)| := by
      by_contra! p
      apply hx
      refine ⟨nonneg_of_mul_nonneg_right (I.lower p.le) hh,(le_div_iff₀ hh).mpr ?_⟩
      rw [mul_comm];exact (I.inside p.le).2
    rw [I.form_out y K,norm_zero,indicator_of_notMem hx]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {l b A M R : ℝ}

theorem jump_coord (x z h : ℝ) :
    I.coord (h*(x-z)) = J.coord (h*x) +
      ((I.coord (h*x)-J.coord (h*x)) + -(h/I.w)*z) := by
  unfold coord;ring

omit [IsProbabilityMeasure μ] in
theorem step_price (j : Step ρ μ l b A M) {x : ℝ} (hx : 0 ≤ x)
    (hh : 0 < h) (hR : h*x ≤ R) :
    -(A*b^3*R/2)*h^2 ≤ j.k h/2 + -(j.charge h)*x := by
  have hp := j.law.pos
  have hr := j.pos
  have ha := hp.trans_le j.law.upper
  have hb := hr.trans_le j.dil.2
  have k : 0 ≤ j.k h := by unfold Step.k cost;have := neg_pos.mpr z_neg;positivity
  have a := mul_le_mul j.law.upper (pow_le_pow_left₀ hr.le j.dil.2 3)
    (by positivity) ha.le
  have p := mul_le_mul a hR (by positivity) (by positivity)
  unfold Step.charge
  linarith only [mul_le_mul_of_nonneg_right p (sq_nonneg h), k]

omit [IsProbabilityMeasure μ] in
theorem dual_transport (j : Step ρ μ l b A M) (hh : 0 < h) (hk : 0 < K)
    (hR : J.height ≤ R)
    (move : ∀ y, |J.coord y| ≤ 1 → exp (-E*h^2)*bump K (J.coord y) ≤
      ∫ t, bump K (J.coord y+offset (I.coord y-J.coord y) (h/I.w) j.Z t) ∂μ)
    (v : Space ρ) (x : ℝ) (hv : 0 ≤ v x) :
    exp (-(A*b^3*R/2+E)*h^2) * (J.form h K x*v x) ≤ dual j h (I.form h K) v x := by
  have nn : 0 ≤ ∫ t, I.form h K (x-j.Z t) ∂μ := integral_nonneg (fun t => I.form_nn hk h _)
  rcases le_or_gt 0 x with hx|hx
  · rw [dual,maskFn,cut_right hx]
    rcases le_or_gt |J.coord (h*x)| 1 with hy|hy
    · have p := exp_le_exp.mpr (step_price j hx hh ((J.inside hy).2.trans hR))
      have q : exp (-E*h^2)*J.form h K x ≤ ∫ t, I.form h K (x-j.Z t) ∂μ := by
        unfold form
        simp_rw [I.jump_coord J]
        rw [integral_const_mul,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (move _ hy) (sqrt_nonneg _)
      have z := mul_le_mul p q (mul_nonneg (exp_pos _).le (J.form_nn hk _ _)) (exp_pos _).le
      rw [exp_add] at z
      rw [show -(A*b^3*R/2+E)*h^2 = -(A*b^3*R/2)*h^2+-E*h^2 by ring, exp_add]
      linarith only [mul_le_mul_of_nonneg_right z hv]
    · rw [J.form_out hy.le K,zero_mul,mul_zero]
      exact mul_nonneg (exp_pos _).le (mul_nonneg nn (mul_nonneg (exp_pos _).le hv))
  · simp [dual,maskFn,hx,J.form_zero hh K x hx]

#print axioms form_mem
#print axioms step_price
#print axioms dual_transport
end AiryODE.Band

namespace AiryODE.Band

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]
  {h l b A M α τ K E R : ℝ} (I J : Band)

theorem advance (grid : Grid ρ) (j : Step ρ μ l b A M) (hh : 0 < h) (hk : 0 < K)
    (hR : J.height ≤ R)
    (move : ∀ y, |J.coord y| ≤ 1 → exp (-E*h^2)*bump K (J.coord y) ≤
      ∫ t, bump K (J.coord y+offset (I.coord y-J.coord y) (h/I.w) j.Z t) ∂μ)
    (v : Space ρ) (hv : Nonneg v) :
    exp (-(A*b^3*R/2+E)*h^2) * pair (J.form h K) v ≤ pair (I.form h K) (j.op hh v) := by
  obtain ⟨i,e⟩ := duality grid j hh (I.continuous_form h K).measurable (I.form_bdd hk h)
    (I.form_mem hh hk) (I.form_zero hh K) v
  rw [e,pair,← integral_const_mul]
  apply integral_mono_ae (((J.form_mem hh hk).integrable_mul (Lp.memLp v)).const_mul _) i
  filter_upwards [hv] with x hx
  exact I.dual_transport J j hh hk hR move v x hx

theorem uniform_motion (ht : 0 < τ) (hb : 0 < b) (hp : 0 < α)
    (ha : 0 < A) (hm : 0 ≤ M) :
    ∃ K C δ : ℝ, 0 < K ∧ 0 < C ∧ 0 < δ ∧
    ∀ {ρ : Measure ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
      [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] (_ : Grid ρ)
      {h : ℝ} (hh : 0 < h) (_ : h ≤ δ)
      (m : ℕ), τ ≤ m*h^2 → ∀ i < m, ∀ j : Step ρ μ l b A M, α ≤ j.a →
      ∀ v : Space ρ, Nonneg v →
      exp (-C*h^2) * pair ((I.line J m (i+1)).form h K) v ≤
        pair ((I.line J m i).form h K) (j.op hh v) := by
  obtain ⟨K,E,δ,hk,he,hδ,z⟩ := transport_step (Ω := Ω) (I.speed_nn J ht)
    (lt_min I.pos J.pos) (min_le_max) hp ha hm
  let R := max I.height J.height
  have rp : 0 < R := I.hp.trans_le (le_max_left _ _)
  refine ⟨K,A*b^3*R/2+E,δ,hk,by positivity,hδ,?_⟩
  intro ρ μ inst inst' inst'' grid h hh hu m time i hi j low v hv
  apply advance _ _ grid j hh hk (I.bounds J m (i+1)).2 _ v hv
  intro x hx
  exact z μ j.Z j.a j.law low _ ⟨hh,hu⟩ _ (I.bounds J m i).1 _ hx _
    (I.speed_bound J hi ht time hx)

#print axioms advance
#print axioms uniform_motion
end AiryODE.Band
