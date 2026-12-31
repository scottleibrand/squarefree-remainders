import AiryRetain

/-! An endpoint may be any bounded nonnegative measurable set containing a
fixed positive interval. Endpoints of the interval can have either convention. -/
noncomputable section
open Real Set MeasureTheory
namespace AiryODE
variable {ρ : Measure ℝ} [IsLocallyFiniteMeasure ρ]

theorem grid_lower (grid : Grid ρ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b-a-2 ≤ ρ.real (Ico a b) := by
  have p := grid_span grid 0 ⌊b⌋₊
  simp only [Nat.cast_zero,zero_add] at p
  have u := measureReal_mono (μ := ρ)
    (Ico_subset_Ico (le_refl (0:ℝ)) (Nat.floor_le (ha.trans hab))) measure_Ico_lt_top.ne
  rw [p,← Ico_union_Ico_eq_Ico ha hab,measureReal_union Ico_disjoint_Ico_same
    measurableSet_Ico measure_Ico_lt_top.ne measure_Ico_lt_top.ne] at u
  linarith only [u,grid_prefix grid ha,Nat.lt_floor_add_one b]

structure Region where
  set : Set ℝ
  meas : MeasurableSet set
  R : ℝ
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  gap : lo < hi
  outside : set ⊆ Ico 0 R
  inside : Ico lo hi ⊆ set

namespace Region
variable (I : Region) {h : ℝ}

def scaled (h : ℝ) := (fun x => h*x) ⁻¹' I.set
theorem measurable (h : ℝ) : MeasurableSet (I.scaled h) :=
  I.meas.preimage (measurable_const.mul measurable_id)

theorem Rp : 0 < I.R := I.pos.trans (I.outside (I.inside ⟨le_rfl,I.gap⟩)).2
theorem support (hh : 0 < h) : I.scaled h ⊆ Ico 0 (I.R/h) := by
  intro x hx
  have q := I.outside hx
  exact ⟨nonneg_of_mul_nonneg_right q.1 hh,(lt_div_iff₀ hh).mpr
    ((mul_comm x h).trans_lt q.2)⟩

theorem core (hh : 0 < h) : Ico (I.lo/h) (I.hi/h) ⊆ I.scaled h := by
  intro x hx
  apply I.inside
  change h*x ∈ Ico I.lo I.hi
  rw [mem_Ico,mul_comm]
  exact ⟨(div_le_iff₀ hh).mp hx.1,(lt_div_iff₀ hh).mp hx.2⟩

theorem finite (hh : 0 < h) : ρ (I.scaled h) ≠ ⊤ :=
  (measure_lt_top_mono (I.support hh) measure_Ico_lt_top).ne

def flag (ρ : Measure ℝ) [IsLocallyFiniteMeasure ρ] (hh : 0 < h) : Space ρ :=
  (memLp_indicator_const 2 (I.measurable h).nullMeasurableSet (1:ℝ)
    (Or.inr (I.finite hh))).toLp _

def vec (ρ : Measure ℝ) [IsLocallyFiniteMeasure ρ] (hh : 0 < h) : Space ρ :=
  √h • I.flag ρ hh

theorem flag_ae (hh : 0 < h) :
    ⇑(I.flag ρ hh) =ᵐ[ρ] (I.scaled h).indicator (fun _ => (1:ℝ)) :=
  (memLp_indicator_const 2 (I.measurable h).nullMeasurableSet 1
    (Or.inr (I.finite hh))).coeFn_toLp

theorem vec_ae (hh : 0 < h) :
    ⇑(I.vec ρ hh) =ᵐ[ρ] (I.scaled h).indicator (fun _ => √h) := by
  filter_upwards [Lp.coeFn_smul (√h) (I.flag ρ hh), I.flag_ae (ρ := ρ) hh] with x a b
  rw [vec,a,Pi.smul_apply,smul_eq_mul,b]
  by_cases hx : x ∈ I.scaled h <;> simp [hx]

theorem positive (ρ : Measure ℝ) [IsLocallyFiniteMeasure ρ] (hh : 0 < h) :
    Nonneg (I.vec ρ hh) := by
  filter_upwards [I.vec_ae (ρ := ρ) hh] with x a
  rw [a]
  by_cases hx : x ∈ I.scaled h <;> simp [hx,sqrt_nonneg]

def size := √(I.R+1)

theorem size_pos : 0 < I.size := by unfold size; have := I.Rp; positivity

theorem norm (grid : Grid ρ) (hh : 0 < h) (hu : h ≤ 1) :
    ‖I.vec ρ hh‖ ≤ I.size := by
  have e : (fun x => I.vec ρ hh x^2) =ᵐ[ρ] (I.scaled h).indicator (fun _ => h) := by
    filter_upwards [I.vec_ae (ρ := ρ) hh] with x a
    rw [a]
    by_cases hx : x ∈ I.scaled h <;> simp [hx,sq_sqrt hh.le]
  have hp := I.Rp
  apply le_of_sq_le_sq _ I.size_pos.le
  rw [NoGap.normIntegral,integral_congr_ae e,integral_indicator_const h (I.measurable h),
    smul_eq_mul,size,sq_sqrt (by positivity)]
  have a := (measureReal_mono (μ := ρ) (I.support hh) measure_Ico_lt_top.ne).trans
    (grid_prefix grid (div_nonneg hp.le hh.le))
  refine (mul_le_mul_of_nonneg_right a hh.le).trans ?_
  rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul]
  exact add_le_add le_rfl hu

theorem width (grid : Grid ρ) (hh : 0 < h) (ht : 4*h ≤ I.hi-I.lo) :
    (I.hi-I.lo)/2 ≤ ρ.real (Ico (I.lo/h) (I.hi/h))*h := by
  have e := mul_le_mul_of_nonneg_right (grid_lower grid (div_nonneg I.pos.le hh.le)
    (div_le_div_of_nonneg_right I.gap.le hh.le)) hh.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hh.ne',div_mul_cancel₀ _ hh.ne'] at e
  linarith

#print axioms Guard.cone
#print axioms grid_lower
#print axioms norm
#print axioms width
end Region
end AiryODE

namespace AiryODE.Region
variable (I : Region) {l b : ℝ}

theorem overlap (hl : 0 < l) (hb : l ≤ b) :
    ∃ p : ℝ, 0 < p ∧ ∀ {ρ : Measure ℝ} [IsLocallyFiniteMeasure ρ] (_grid : Grid ρ)
      {h : ℝ} (hh : 0 < h) (_hu : h ≤ 1) (_ : 4*h ≤ I.hi-I.lo) (r : ℝ),
      r ∈ Icc l b → p ≤ projection h r (I.vec ρ hh) := by
  obtain ⟨c,hc,f⟩ := compact_floor (b := b*I.hi) (mul_pos hl I.pos)
  obtain ⟨D,d⟩ := domination hl
  have hw := sub_pos.mpr I.gap
  refine ⟨(I.hi-I.lo)/2*c,by positivity,?_⟩
  intro ρ inst grid h hh hu ht r hr
  let v := I.vec ρ hh
  have e : Integrable (fun x => test h r x * v x) ρ :=
    (d.mem grid hl hh hu hr.1).integrable_mul (Lp.memLp v)
  have nn : ∀ᵐ x ∂ρ, 0 ≤ test h r x*v x := by
    filter_upwards [I.positive ρ hh] with x hx
    exact mul_nonneg (test_pos hh.le (hl.le.trans hr.1) x) hx
  let u := Ico (I.lo/h) (I.hi/h)
  have bnd : ∀ᵐ x ∂ρ.restrict u, h*c ≤ test h r x*v x := by
    filter_upwards [ae_restrict_mem (s := u) measurableSet_Ico,
      ae_restrict_of_ae (I.vec_ae (ρ := ρ) hh)] with x hx a
    have v1 : v x = √h := a.trans (indicator_of_mem (I.core hh hx) _)
    have x0 := (I.support hh (I.core hh hx)).1
    have left := (div_le_iff₀ hh).mp hx.1
    have right := (lt_div_iff₀ hh).mp hx.2
    have cm : r*(h*x) ∈ Icc (l*I.lo) (b*I.hi) := by
      rw [mul_comm h x]
      exact ⟨mul_le_mul hr.1 left I.pos.le (hl.le.trans hr.1),
        mul_le_mul hr.2 right.le (mul_nonneg x0 hh.le) (hl.le.trans hb)⟩
    rw [v1,test,cut_right x0,shape,mul_right_comm,← sq,sq_sqrt hh.le]
    exact mul_le_mul_of_nonneg_left (f _ cm) hh.le
  have y := integral_mono_ae (integrableOn_const (measure_Ico_lt_top (μ := ρ)).ne)
    e.integrableOn bnd
  rw [setIntegral_const,smul_eq_mul,← mul_assoc] at y
  exact (mul_le_mul_of_nonneg_right (I.width grid hh ht) hc.le).trans
    (y.trans (setIntegral_le_integral e nn))

#print axioms overlap
end AiryODE.Region

namespace AiryODE
variable {Ω : Type*} [MeasurableSpace Ω] {l b A M α V T h : ℝ}

structure Launch (Ω : Type*) [MeasurableSpace Ω] (l b A M α V : ℝ) (I : Region)
    extends Guard Ω l b A M α V where
  pI : ℝ
  posI : 0 < pI
  overlapI : ∀ {ρ : Measure ℝ} [IsLocallyFiniteMeasure ρ] (_ : Grid ρ)
    {h : ℝ} (hh : 0 < h) (_ : h ≤ 1) (_ : 4*h ≤ I.hi-I.lo) (r : ℝ),
      r ∈ Icc l b → pI ≤ projection h r (I.vec ρ hh)
  initI : toGuard.mult B * (2*I.size) ≤ exp q * pI

theorem launch_exists (hl : 0 < l) (hlb : l ≤ b) (ha : 0 < A) (hm : 0 ≤ M)
    (hα : 0 < α) (hv : 0 ≤ V) (I : Region) : Nonempty (Launch Ω l b A M α V I) := by
  obtain ⟨g⟩ := guard_exists (Ω := Ω) hl hlb ha hm hα hv
  obtain ⟨p,hp,f⟩ := I.overlap hl hlb
  let q := max g.q (g.mult g.B * (2*I.size)/p)
  have le : g.q ≤ q := le_max_left _ _
  have z := exp_le_exp.mpr le
  let a : Guard Ω l b A M α V := { g with
    q := q, qp := g.qp.trans_le le
    start := g.start.trans (mul_le_mul_of_nonneg_right z g.pp.le)
    slack := g.slack.trans (mul_le_mul_of_nonneg_left z (by positivity)) }
  have e : g.mult g.B * (2*I.size)/p ≤ q := le_max_right _ _
  exact ⟨⟨a,p,hp,f,(div_le_iff₀ hp).mp (e.trans (by change q ≤ exp q;linarith [add_one_le_exp q]))⟩⟩

namespace Launch
variable {I : Region} (g : Launch Ω l b A M α V I)
variable {ρ : Measure ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]

def amount (T : ℝ) := exp (g.q-2*T*g.chargeLoss-g.budgetAt V)*g.pI

theorem amount_pos (T : ℝ) : 0 < g.amount T := mul_pos (exp_pos _) g.posI

theorem through (grid : Grid ρ) (s : g.Small h) (width : 4*h ≤ I.hi-I.lo)
    (j : ℕ → Step ρ μ l b A M) (n : ℕ)
    (low : ∀ i < n, α ≤ (j i).a) (var : tv j n ≤ V) (time : n*h^3 ≤ T) :
    let u := product j s.mesh.pos n (I.vec ρ s.mesh.pos)
    g.mass h g.B u ≤ exp (g.budgetAt V)*projection h (scale j n) u ∧
      g.amount T ≤ projection h (scale j n) u := by
  have f := g.overlapI grid s.mesh.pos s.mesh.unit width _ (scale_mem j 0)
  apply g.cone grid s j n low var time _ (I.positive ρ s.mesh.pos) g.pI g.posI.le _ f
  have a := (aux_pair grid g.large s.mesh.pos s.mesh.unit (I.vec ρ s.mesh.pos)).trans
    (mul_le_mul_of_nonneg_left (I.norm grid s.mesh.pos s.mesh.unit) (by norm_num))
  exact (mul_le_mul_of_nonneg_left a (g.mult_pos g.Bpos).le).trans (g.initI.trans
    (mul_le_mul_of_nonneg_left f (exp_pos _).le))

#print axioms launch_exists
#print axioms through
end Launch
end AiryODE
