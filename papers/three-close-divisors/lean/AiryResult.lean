import AiryEndpoints

/-! Generalized survival with bounded total variation. The order of quantifiers
makes all constants uniform in the mesh, time, innovation laws and grid.
The arbitrary-time version explicitly exhibits the linear log error in n h³. -/
noncomputable section
open Real Set MeasureTheory
open scoped RealInnerProductSpace
namespace AiryODE

variable {Ω : Type*} [MeasurableSpace Ω] {l b A M α V τ T : ℝ}

theorem Guard.floor_time (g : Guard Ω l b A M α V) (T : ℝ) :
    g.floorNorm T = g.floorNorm 0 * exp (-(2*g.chargeLoss)*T) := by
  unfold floorNorm gain
  rw [show g.q-2*T*g.chargeLoss-g.budgetAt V =
    (g.q-2*0*g.chargeLoss-g.budgetAt V)+-(2*g.chargeLoss)*T by ring,exp_add]
  ring

theorem Guard.floor_pos (g : Guard Ω l b A M α V) : 0 < g.floorNorm 0 := by
  have a := g.dom.pos
  have u := Data.price_pos g.hl
  have w := Data.price_pos one_pos
  have p := g.gain_pos 0
  unfold floorNorm
  positivity

/-- Uniform for all times. The norm estimate includes the empty product.
The pairing estimate allows arbitrary positive diffusive duration. -/
theorem any_time (hl : 0 < l) (hlb : l ≤ b) (ha : 0 < A) (hm : 0 ≤ M)
    (hα : 0 < α) (hv : 0 ≤ V) (I J : Region) (ht : 0 < τ) :
    ∃ c D δ : ℝ, 0 < c ∧ 0 < D ∧ 0 < δ ∧
    ∀ {ρ : Measure ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
      [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] (_ : Grid ρ)
      {h : ℝ} (hh : 0 < h) (_ : h ≤ δ)
      (j : ℕ → Step ρ μ l b A M) (n : ℕ),
      (∀ i < n, α ≤ (j i).a) → tv j n ≤ V →
      let U := product j hh n
      let B := h*⟪I.flag ρ hh,U (J.flag ρ hh)⟫
      c * exp (-D*(n*h^3)) ≤ ‖U‖ ∧ ‖U‖ ≤ exp (D*(n*h^3)) ∧
      B ≤ I.size * J.size * ‖U‖ ∧
      (τ ≤ n*h^2 → c * exp (-D*(n*h^3)) ≤ B) := by
  obtain ⟨g⟩ := launch_exists (Ω := Ω) hl hlb ha hm hα hv J
  obtain ⟨c,δ,cp,dp,e⟩ := g.endpoints I ht
  obtain ⟨σ,sp,s⟩ := g.eventually_small
  let D := max (2*g.chargeLoss) (unitCost b A M/2)
  have p : 0 < D := lt_of_lt_of_le (by have := g.chargeLoss_pos;positivity) (le_max_left _ _)
  have fp := g.floor_pos
  refine ⟨min c (g.floorNorm 0),D,min δ σ,lt_min cp fp,p,lt_min dp sp,?_⟩
  intro ρ μ inst inst' inst'' grid h hh hu j n low var
  have u := le_min_iff.mp hu
  have m := s _ ⟨hh,u.2⟩
  have a := g.norm_uniform grid m j n low var (le_refl ((n:ℝ)*h^3))
  have t : 0 ≤ n*h^3 := by positivity
  have bnd := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (show 2*g.chargeLoss ≤ D from le_max_left _ _)) t)
  refine ⟨?_,a.2.2.trans ?_,I.op_upper J grid hh m.mesh.unit _,fun time => ?_⟩
  · refine le_trans ?_ a.2.1
    rw [g.floor_time (n*h^3)]
    exact mul_le_mul (min_le_right _ _) bnd (exp_pos _).le fp.le
  · apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right
      (show unitCost b A M/2 ≤ D from le_max_right _ _) t]
  · exact (mul_le_mul (min_le_left _ _) bnd (exp_pos _).le cp.le).trans
      (e grid m u.1 j n low var time)

/-- The bounded-error spectral theorem. Time is bounded by T h⁻³.
Only the endpoint lower bound needs the lower time assumption. -/
theorem generalized (hl : 0 < l) (hlb : l ≤ b) (ha : 0 < A) (hm : 0 ≤ M)
    (hα : 0 < α) (hv : 0 ≤ V) (I J : Region) (ht : 0 < τ) (T : ℝ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
    ∀ {ρ : Measure ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
      [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] (_ : Grid ρ)
      {h : ℝ} (hh : 0 < h) (_ : h ≤ δ)
      (j : ℕ → Step ρ μ l b A M) (n : ℕ),
      (∀ i < n, α ≤ (j i).a) → tv j n ≤ V → n*h^3 ≤ T →
      let U := product j hh n
      let B := h*⟪I.flag ρ hh,U (J.flag ρ hh)⟫
      c ≤ ‖U‖ ∧ ‖U‖ ≤ C ∧ B ≤ C ∧ (τ ≤ n*h^2 → c ≤ B) := by
  obtain ⟨c,D,δ,cp,dp,hδ,e⟩ := any_time (Ω := Ω) hl hlb ha hm hα hv I J ht
  have ip := I.size_pos
  have jp := J.size_pos
  refine ⟨c * exp (-D*T),max 1 (I.size*J.size)*exp (D*T),δ,by positivity,by positivity,hδ,?_⟩
  intro ρ μ inst inst' inst'' grid h hh hu j n low var time
  obtain ⟨a,u,w,y⟩ := e grid hh hu j n low var
  have bnd := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left time (neg_nonpos.mpr dp.le))) cp.le
  have up := u.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left time dp.le))
  exact ⟨bnd.trans a,up.trans (le_mul_of_one_le_left (exp_pos _).le (le_max_left _ _)),
    w.trans (mul_le_mul (le_max_right _ _) up (norm_nonneg _)
      (zero_le_one.trans (le_max_left _ _))),fun t => bnd.trans (y t)⟩

#print axioms any_time
#print axioms generalized
end AiryODE
