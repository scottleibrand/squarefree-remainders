import AiryRegion

/-! The cone inequality confines a fixed fraction of the Airy projection
to a positive compact interval, uniformly in the dilation and the grid. -/
noncomputable section
open Real MeasureTheory Set
open scoped RealInnerProductSpace
namespace AiryODE
variable {B l b D ε : ℝ}

theorem Dom.decay (d : Dom l D) (hl : 0 < l) {r t : ℝ} (hr : l ≤ r) (ht : 0 ≤ t) :
    F (r*t) ≤ D*exp (-(l*t)) := by
  simpa [test,env,shape,envelopeFn,ht] using d.plain hl one_pos hr t

theorem Dom.outside (d : Dom l D) (hl : 0 < l) (hlb : l ≤ b) (hb : 0 < B) (he : 0 < ε) :
    ∃ a R : ℝ, 0 < a ∧ a < R ∧ ∀ r ∈ Icc l b, ∀ t ≥ 0, t ∉ Icc a R →
      F (r*t) ≤ ε*gauge B t := by
  have bp := hl.trans_le hlb
  have ep : 0 < ε/(1+B) := by positivity
  obtain ⟨δ,hδ,c⟩ := Metric.continuousAt_iff.mp (cF.continuousAt (x := 0)) _ ep
  let a := min 1 (δ/b)
  let C := priceAux B (l/2)
  have cp : 0 < C := priceAux_pos hb _
  let R := max 2 (D*C/(ε*(l/2)))
  have au : a ≤ 1 := min_le_left _ _
  have ru : 2 ≤ R := le_max_left _ _
  refine ⟨a,R,by unfold a;positivity,by linarith,?_⟩
  intro r hr t ht out
  by_cases lo : t < a
  · have rt := mul_nonneg (hl.le.trans hr.1) ht
    have rδ := (mul_le_mul_of_nonneg_right hr.2 ht).trans_lt
      ((mul_comm b t).trans_lt ((lt_div_iff₀ bp).mp (lo.trans_le (min_le_right _ _))))
    have s := c (show dist (r*t) 0 < δ by rwa [Real.dist_eq,sub_zero,abs_of_nonneg rt])
    rw [F0,Real.dist_eq,sub_zero,abs_of_nonneg (F_nonneg rt)] at s
    refine s.le.trans ?_
    rw [gauge,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left he.le (by positivity) (by
      have : t^2 ≤ 1 := by nlinarith
      exact add_le_add le_rfl (mul_le_of_le_one_right hb.le this))
  have hi : R < t := lt_of_not_ge fun x => out ⟨le_of_not_gt lo,x⟩
  have p := (div_le_iff₀ (show 0 < ε*(l/2) by positivity)).mp
    ((le_max_right _ _).trans hi.le : D*C/(ε*(l/2)) ≤ t)
  have y : D*C * exp (-(l/2*t)) ≤ ε := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [p,mul_le_mul_of_nonneg_left (add_one_le_exp (l/2*t)) he.le,he]
  refine (d.decay hl hr.1 ht).trans ?_
  rw [show -(l*t) = -(l/2*t) + -(l/2*t) by ring,exp_add]
  have u : exp (-(l/2*t)) ≤ C*gauge B t := exp_gauge (by positivity) hb ht
  have w := mul_le_mul_of_nonneg_left u (mul_nonneg d.pos.le (exp_pos (-(l/2*t))).le)
  linarith only [w,mul_le_mul_of_nonneg_right y (gauge_pos hb t).le]

#print axioms Dom.outside

def interval (a b : ℝ) (ha : 0 < a) (hab : a < b) : Region where
  set := Icc a b
  meas := measurableSet_Icc
  R := b+1
  lo := a
  hi := b
  pos := ha
  gap := hab
  outside := fun x hx => ⟨ha.le.trans hx.1,by linarith [hx.2]⟩
  inside := Ico_subset_Icc_self

variable {ρ : Measure ℝ} [IsLocallyFiniteMeasure ρ] {h r a R : ℝ}

theorem Dom.major (d : Dom l D) (hl : 0 < l) (hb : 0 < B) (he : 0 < ε)
    (ha : 0 < a) (hab : a < R) (hh : 0 < h) (hr : l ≤ r)
    (out : ∀ t ≥ 0, t ∉ Icc a R → F (r*t) ≤ ε*gauge B t) :
    ∀ᵐ x ∂ρ, test h r x ≤ D*(interval a R ha hab).vec ρ hh x + ε*aux h B x := by
  let I := interval a R ha hab
  filter_upwards [I.vec_ae (ρ := ρ) hh, I.positive ρ hh] with x e p
  change _ ≤ D * I.vec ρ hh x + _
  rcases le_or_gt 0 x with hx|hx
  · have ht := mul_nonneg hh.le hx
    rw [test,cut_right hx,shape]
    by_cases j : h*x ∈ Icc a R
    · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg he.le (aux_pos hb _ _)))
      rw [e,indicator_of_mem (show x ∈ I.scaled h from j),mul_comm D]
      exact mul_le_mul_of_nonneg_left ((d.decay hl hr ht).trans
        (mul_le_of_le_one_right d.pos.le (exp_le_one_iff.mpr (by
          have := mul_nonneg hl.le ht; linarith)))) (sqrt_nonneg _)
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg d.pos.le p))
      rw [aux,cut_right hx,mul_left_comm ε]
      exact mul_le_mul_of_nonneg_left (out _ ht j) (sqrt_nonneg _)
  · simp only [test,cut_left hx,aux_zero _ _ _ hx,mul_zero,add_zero]
    exact mul_nonneg d.pos.le p
end AiryODE

namespace AiryODE
variable {ρ : Measure ℝ}

theorem inner_eq (u v : Space ρ) : ⟪u,v⟫ = ∫ x, u x * v x ∂ρ := by
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [Real.inner_apply])

theorem major_pair {f k : ℝ → ℝ} (hf : MemLp f 2 ρ) (hk : MemLp k 2 ρ)
    (v u : Space ρ) (hu : Nonneg u) {D ε : ℝ}
    (e : ∀ᵐ x ∂ρ, f x ≤ D*v x + ε*k x) :
    pair f u ≤ D*⟪v,u⟫ + ε*pair k u := by
  have j : Integrable (fun x => v x * u x) ρ := (Lp.memLp v).integrable_mul (Lp.memLp u)
  have m : Integrable (fun x => k x * u x) ρ := hk.integrable_mul (Lp.memLp u)
  rw [pair,pair,inner_eq,← integral_const_mul,← integral_const_mul,
    ← integral_add (j.const_mul _) (m.const_mul _)]
  apply integral_mono_ae (hf.integrable_mul (Lp.memLp u)) ((j.const_mul _).add (m.const_mul _))
  filter_upwards [e,hu] with x h hx
  change f x * u x ≤ D*(v x*u x)+ε*(k x*u x)
  rw [← mul_assoc,← mul_assoc ε,← add_mul]
  exact mul_le_mul_of_nonneg_right h hx

namespace Guard
variable {Ω : Type*} [MeasurableSpace Ω] {l b A M α V : ℝ} (g : Guard Ω l b A M α V)
theorem compact :
    ∃ K : Region, (∃ a : ℝ, 0 < a ∧ ∀ x ∈ K.set, a ≤ x) ∧ ∀ {ρ : Measure ℝ} [IsLocallyFiniteMeasure ρ] (_ : Grid ρ)
      {h : ℝ} (s : g.Small h) (r : ℝ), r ∈ Icc l b → ∀ u : Space ρ, Nonneg u →
        g.mass h g.B u ≤ exp (g.budgetAt V)*projection h r u →
        projection h r u ≤ 2*g.D*⟪K.vec ρ s.mesh.pos,u⟫ := by
  let ε := g.mult g.B/(2*exp (g.budgetAt V))
  have ep : 0 < ε := by have := g.mult_pos g.Bpos;unfold ε;positivity
  obtain ⟨a,R,ha,hR,out⟩ := g.dom.outside g.hl g.hlb g.Bpos ep
  refine ⟨interval a R ha hR,⟨a,ha,fun _ hx => hx.1⟩,?_⟩
  intro ρ inst grid h s r hr u hu q
  have x := g.dom.major g.hl g.Bpos ep ha hR s.mesh.pos hr.1 (ρ := ρ) (out r hr)
  have y := major_pair (g.dom.mem grid g.hl s.mesh.pos s.mesh.unit hr.1)
    (aux_mem grid g.large s.mesh.pos s.mesh.unit) _ _ hu x
  have z : ε * pair (aux h g.B) u ≤ projection h r u / 2 := by
    unfold ε
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    unfold Data.mass at q
    linarith only [q]
  unfold projection at z ⊢
  linarith only [y,z]

#print axioms compact
end Guard

namespace Launch
variable {Ω : Type*} [MeasurableSpace Ω] {l b A M α V : ℝ} {I : Region}
  (g : Launch Ω l b A M α V I)

theorem capture :
    ∃ K : Region, (∃ a : ℝ, 0 < a ∧ ∀ x ∈ K.set, a ≤ x) ∧ ∀ {ρ : Measure ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
      [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] (_ : Grid ρ)
      {h : ℝ} (s : g.Small h) (_ : 4*h ≤ I.hi-I.lo)
      (j : ℕ → Step ρ μ l b A M) (n : ℕ) {T : ℝ},
      (∀ i < n, α ≤ (j i).a) → tv j n ≤ V → n*h^3 ≤ T →
      g.amount T/(2*g.D) ≤ ⟪K.vec ρ s.mesh.pos,product j s.mesh.pos n (I.vec ρ s.mesh.pos)⟫ := by
  obtain ⟨K,hK,k⟩ := g.compact
  refine ⟨K,hK,?_⟩
  intro ρ μ inst inst' inst'' grid h s width j n T low var time
  have w := g.through grid s width j n low var time
  have z := k grid s _ (scale_mem j n) _ (product_pos j s.mesh.pos n (I.positive _ _)) w.1
  exact (div_le_iff₀' (by have := g.dom.pos;positivity : 0 < 2*g.D)).mpr (w.2.trans z)

#print axioms capture
end Launch
end AiryODE
