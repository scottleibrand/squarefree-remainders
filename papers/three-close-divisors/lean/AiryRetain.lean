import AiryInvariant

/-! An unconditional positive lower bound for the normalized product between
the exponential seed and the final Airy test, uniform across all lengths up
to T h⁻³. No block mixing or lower bounds for point probabilities. -/
noncomputable section
open Real Set MeasureTheory
open scoped RealInnerProductSpace
namespace AiryODE.Guard

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]
  {l b A M α V T h : ℝ} (g : Guard Ω l b A M α V)

omit [ρ.InnerRegularCompactLTTop] in
theorem first (grid : Grid ρ) (s : g.Small h) (r : ℝ) (hr : r ∈ Icc l b) :
    g.mass h g.B (seed grid s.mesh.pos s.mesh.unit) ≤
      exp (g.budgetAt 0)*projection h r (seed grid s.mesh.pos s.mesh.unit) := by
  let v := seed grid s.mesh.pos s.mesh.unit
  have a := (aux_pair grid g.large s.mesh.pos s.mesh.unit v).trans
    (mul_le_mul_of_nonneg_left (seed_bound grid s.mesh.pos s.mesh.unit) (by norm_num))
  rw [show g.budgetAt 0 = g.q by simp [budgetAt]]
  exact (mul_le_mul_of_nonneg_left a (g.mult_pos g.Bpos).le).trans (g.start.trans
    (mul_le_mul_of_nonneg_left (g.overlap grid s.mesh.pos s.mesh.unit r hr) (exp_pos _).le))

theorem next (grid : Grid ρ) (s : g.Small h) (j : Step ρ μ l b A M) (ha : α ≤ j.a)
    (r : ℝ) (hr : r ∈ Icc l b) (v : Space ρ) (hv : Nonneg v)
    {w w' : ℝ} (wa : 0 ≤ w) (wb : w' ≤ V) (wc : w' = w+|j.r-r|)
    (bound : g.mass h g.B v ≤ exp (g.budgetAt w) * projection h r v) :
    g.mass h g.B (j.op s.mesh.pos v) ≤ exp (g.budgetAt w') * projection h j.r (j.op s.mesh.pos v) ∧
    exp (-2*(g.chargeLoss*h^3)) * (exp (g.budgetAt w)*projection h r v) ≤
      exp (g.budgetAt w') * projection h j.r (j.op s.mesh.pos v) := by
  have hh := s.mesh.pos
  have hj : g.budgetAt w' = g.budgetAt w * exp (g.L*|j.r-r|) := by
    rw [wc,budgetAt,budgetAt,mul_add,exp_add,mul_assoc]
  have hq : 0 ≤ g.budgetAt w := (mul_pos g.qp (exp_pos _)).le
  have e := g.transfer grid s.mesh g.large hr j.dil v hv hq hj bound
  have dr := g.mass_upper grid j s.mesh g.large
    (g.drift μ j.Z j.a j.law ha h hh s.low s.mid j.r j.dil) v hv
  have ec := g.chargeLoss_pos
  have cp := g.Cpos
  apply invariant_step (δ := α*h^2/4) (S := projection h j.r v)
    (f := g.mult g.B*g.J*h^2) (c := g.C*h^3) (g.mass_nonneg g.Bpos h hv)
    (by positivity) (by positivity) _ _ bound e (g.mass_lower grid j s.mesh g.large v hv)
  · rw [show -4*(α*h^2/4) = -α*h^2 by ring];exact dr
  · rw [mul_right_comm,chargeLoss]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (g.budget_mono wb)) cp.le) (by positivity)
  · have q : g.q ≤ g.budgetAt w' := by
      have y := g.budget_mono (show 0 ≤ w' by rw [wc]; exact add_nonneg wa (abs_nonneg _))
      simpa only [budgetAt,mul_zero,exp_zero,mul_one] using y
    have a := g.slack.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr q)
      (div_nonneg g.low.le (by norm_num)))
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg h)]
  · linarith only [mul_le_mul_of_nonneg_right s.loss (sq_nonneg h)]
  · linarith only [s.margin]

theorem cone (grid : Grid ρ) (s : g.Small h) (j : ℕ → Step ρ μ l b A M) (n : ℕ)
    (low : ∀ i < n, α ≤ (j i).a) (var : tv j n ≤ V) (time : n*h^3 ≤ T)
    (v : Space ρ) (hv : Nonneg v) (p : ℝ) (hp : 0 ≤ p)
    (bound : g.mass h g.B v ≤ exp g.q * projection h (scale j 0) v)
    (floor : p ≤ projection h (scale j 0) v) :
    let u := product j s.mesh.pos n v
    g.mass h g.B u ≤ exp (g.budgetAt V)*projection h (scale j n) u ∧
      exp (g.q-2*T*g.chargeLoss-g.budgetAt V) * p ≤ projection h (scale j n) u := by
  let q := fun i => g.budgetAt (tv j i)
  let U := fun i => g.mass h g.B (orbit j s.mesh.pos v i)
  let P := score j s.mesh.pos v
  have start : U 0 ≤ exp (q 0)*P 0 := by
    rw [show q 0 = g.q by simp [q,budgetAt,tv]]; exact bound
  have steps := all_steps (P := P) (U := U) (q := q) (γ := g.chargeLoss*h^3) n start
    (fun i hi => g.next grid s (j i) (low i hi) _ (scale_mem j i) (orbit j s.mesh.pos v i)
      (product_pos j s.mesh.pos i hv)
      (show 0 ≤ tv j i from tv_mono j (Nat.zero_le i))
      ((tv_mono j hi).trans var) rfl)
  have b : p ≤ P 0 := floor
  have q0 : q 0 = g.q := by simp [q,budgetAt,tv]
  have qn : q n ≤ g.budgetAt V := g.budget_mono var
  have pn : 0 ≤ P n := by
    apply integral_nonneg_of_ae
    filter_upwards [product_pos j s.mesh.pos n hv] with x hx
    exact mul_nonneg (test_pos s.mesh.pos.le (g.hl.le.trans (scale_mem j n).1) x) hx
  refine ⟨steps.1.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr qn) pn),?_⟩
  apply le_of_mul_le_mul_left _ (exp_pos (q n))
  refine le_trans ?_ steps.2
  rw [← mul_assoc,← exp_add]
  exact mul_le_mul (exp_le_exp.mpr (by
    linarith only [q0,qn,mul_le_mul_of_nonneg_right time g.chargeLoss_pos.le]))
    b hp (exp_pos _).le

theorem middle (grid : Grid ρ) (s : g.Small h) (j : ℕ → Step ρ μ l b A M) (n : ℕ)
    (low : ∀ i < n, α ≤ (j i).a) (var : tv j n ≤ V) (time : n*h^3 ≤ T) :
    g.gain T ≤ projection h (scale j n)
      (product j s.mesh.pos n (seed grid s.mesh.pos s.mesh.unit)) :=
  (g.cone grid s j n low var time _ (seed_positive grid s.mesh.pos s.mesh.unit)
    g.p g.pp.le (by simpa only [budgetAt,mul_zero,exp_zero,mul_one] using (g.first grid s _ (scale_mem j 0)))
    (g.overlap grid s.mesh.pos s.mesh.unit _ (scale_mem j 0))).2

#print axioms first
#print axioms next
#print axioms middle
end AiryODE.Guard

namespace AiryODE.Guard
variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]
  {l b A M α V T h : ℝ} (g : Guard Ω l b A M α V)

def ceiling (b A M T : ℝ) := exp (T*unitCost b A M/2)
def floorNorm (T : ℝ) := g.gain T / (g.D * price l * price 1)

theorem norm_uniform (grid : Grid ρ) (s : g.Small h) (j : ℕ → Step ρ μ l b A M) (n : ℕ)
    (low : ∀ i < n, α ≤ (j i).a) (var : tv j n ≤ V) (time : n*h^3 ≤ T) :
    0 < g.floorNorm T ∧ g.floorNorm T ≤ ‖product j s.mesh.pos n‖ ∧
    ‖product j s.mesh.pos n‖ ≤ ceiling b A M T := by
  have a := g.dom.pos
  have b1 := Data.price_pos g.hl
  have b2 := Data.price_pos one_pos
  have c := g.gain_pos T
  let v := seed grid s.mesh.pos s.mesh.unit
  let U := product j s.mesh.pos n
  have hu : Nonneg (U v) := product_pos j s.mesh.pos n (seed_positive grid s.mesh.pos s.mesh.unit)
  refine ⟨by unfold floorNorm;positivity,?_,uniform_upper j s.mesh.pos s.mesh.unit n time g.unit_pos.le⟩
  apply (div_le_iff₀ (by positivity : 0 < g.D*price l*price 1)).mpr
  have q := g.middle grid s j n low var time
  have r : projection h (scale j n) (U v) ≤ g.D * pair (env h l) (U v) := by
    unfold projection pair
    rw [← integral_const_mul]
    apply integral_mono_ae
      ((g.dom.mem grid g.hl s.mesh.pos s.mesh.unit (scale_mem j n).1).integrable_mul (Lp.memLp _))
      (((env_mem grid g.hl s.mesh.pos s.mesh.unit).integrable_mul (Lp.memLp _)).const_mul _)
    filter_upwards [hu] with x hx
    simp only [Pi.mul_apply]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (g.dom.plain g.hl s.mesh.pos (scale_mem j n).1 x) hx
  refine (q.trans r).trans ?_
  have z := (U.le_opNorm v).trans (mul_le_mul_of_nonneg_left
    (seed_bound grid s.mesh.pos s.mesh.unit) (norm_nonneg _))
  have y := (env_pair grid g.hl s.mesh.pos s.mesh.unit (U v)).trans
    (mul_le_mul_of_nonneg_left z b1.le)
  exact (mul_le_mul_of_nonneg_left y a.le).trans_eq (by unfold U;ring)

#print axioms norm_uniform
end AiryODE.Guard
