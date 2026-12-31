import AiryTwo

/-! A one-step invariant replaces the diffusive-block contraction argument.
U is auxiliary mass, P is Airy projection, S uses the new dilation before
applying the step. Only O(h³) of the O(h²) drift margin is used for errors. -/
noncomputable section
open Real MeasureTheory Set
namespace AiryODE

theorem invariant_step {P S U P' U' q q' γ δ c f : ℝ}
    (u0 : 0 ≤ U) (c0 : 0 ≤ c) (γ0 : 0 ≤ γ) (γδ : γ ≤ δ) (δ1 : δ ≤ 1/4)
    (bound : U ≤ exp q * P) (transfer : exp q * P ≤ exp q' * S)
    (loss : S-c*U ≤ P') (drift : U' ≤ exp (-4*δ)*U+f*S)
    (error : c*exp q' ≤ γ) (force : f ≤ δ*exp q') :
    U' ≤ exp q' * P' ∧ exp (-2*γ)*(exp q * P) ≤ exp q' * P' := by
  have s0 : 0 ≤ S := nonneg_of_mul_nonneg_right (u0.trans (bound.trans transfer)) (exp_pos _)
  have d0 := γ0.trans γδ
  have e : c*U ≤ γ*S := (mul_le_mul_of_nonneg_left (bound.trans transfer) c0).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right error s0)
  have p : (1-γ)*S ≤ P' := by linarith only [loss,e]
  have r : exp (-4*δ) ≤ 1-2*δ := by
    rw [show -4*δ = -2*(2*δ) by ring]
    exact NoGap.retain (by linarith) (by linarith)
  constructor
  · have u := (mul_le_mul_of_nonneg_left (bound.trans transfer) (exp_pos (-4*δ)).le).trans
      (mul_le_mul_of_nonneg_right r (mul_nonneg (exp_pos _).le s0))
    linarith only [drift,u,mul_le_mul_of_nonneg_right force s0,
      mul_le_mul_of_nonneg_right γδ (mul_nonneg (exp_pos q').le s0),
      mul_le_mul_of_nonneg_left p (exp_pos q').le]
  · refine (mul_le_mul_of_nonneg_left transfer (exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (NoGap.retain γ0 (by linarith)) s0).trans p)
      (exp_pos _).le

theorem all_steps {P U q : ℕ → ℝ} {γ : ℝ} (n : ℕ)
    (start : U 0 ≤ exp (q 0)*P 0)
    (step : ∀ i < n, U i ≤ exp (q i)*P i →
      U (i+1) ≤ exp (q (i+1))*P (i+1) ∧
      exp (-2*γ)*(exp (q i)*P i) ≤ exp (q (i+1))*P (i+1)) :
    U n ≤ exp (q n)*P n ∧ exp (q 0-2*n*γ)*P 0 ≤ exp (q n)*P n := by
  induction n with
  | zero => exact ⟨start,by simp⟩
  | succ n ih =>
    have t := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have s := step n (Nat.lt_succ_self _) t.1
    refine ⟨s.1,?_⟩
    have p := mul_le_mul_of_nonneg_left t.2 (exp_pos (-2*γ)).le
    rw [← mul_assoc,← exp_add] at p
    rw [Nat.cast_succ,show q 0-2*(n+1:ℝ)*γ = -2*γ+(q 0-2*n*γ) by ring]
    exact p.trans s.2

#print axioms invariant_step
#print axioms all_steps
end AiryODE

namespace AiryODE
/-- All constants except the time budget, endpoint intervals and mesh cutoff. -/
structure Guard (Ω : Type*) [MeasurableSpace Ω] (l b A M α V : ℝ) extends Data Ω l b A M where
  low : 0 < α
  variation : 0 ≤ V
  B : ℝ
  large : 1 ≤ B
  J : ℝ
  jp : 0 < J
  drift : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Z : Ω → ℝ) (a : ℝ), Law μ Z a A M → α ≤ a →
      ∀ h > 0, 2*B^2*M*h ≤ α → 3*B*A*h^2 ≤ 1/2 →
      ∀ r ∈ Icc l b, ∀ t ≥ 0,
        paidGauge μ Z a h r t B ≤ exp (-α*h^2) * gauge B t + J*h^2 * F (r*t)
  p : ℝ
  pp : 0 < p
  overlap : ∀ {ρ : Measure ℝ} [IsLocallyFiniteMeasure ρ] (grid : Grid ρ)
      {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) (r : ℝ), r ∈ Icc l b →
        p ≤ projection h r (seed grid hh hu)
  q : ℝ
  qp : 0 < q
  start : toData.mult B*(2*price 1) ≤ exp q * p
  slack : toData.mult B * J ≤ α/4 * exp q

variable {Ω : Type*} [MeasurableSpace Ω] {l b A M α V : ℝ}

theorem guard_exists (hl : 0 < l) (hlb : l ≤ b) (ha : 0 < A) (hm : 0 ≤ M)
    (hα : 0 < α) (hv : 0 ≤ V) : Nonempty (Guard Ω l b A M α V) := by
  obtain ⟨d⟩ := data_exists (Ω := Ω) hl hlb ha hm
  let B := -z*b^2 + 4
  have hb : 1 ≤ B := by unfold B; linarith [mul_nonneg (neg_pos.mpr z_neg).le (sq_nonneg b)]
  have dp := d.mult_pos (zero_lt_one.trans_le hb)
  obtain ⟨J,jp,j⟩ := gauge_drift (Ω := Ω) (M := M) hl hlb hα ha (le_refl B)
  obtain ⟨p,pp,o⟩ := start_floor hl hlb
  let q := d.mult B*(2*price 1)/p + d.mult B*J/(α/4)
  have a := Data.price_pos (zero_lt_one : (0:ℝ) < 1)
  have u : 0 < d.mult B*(2*price 1)/p := by positivity
  have v : 0 < d.mult B*J/(α/4) := by positivity
  refine ⟨⟨d,hα,hv,B,hb,J,jp, j,p,pp,o,q,add_pos u v,?_,?_⟩⟩
  · apply (div_le_iff₀ pp).mp
    exact le_trans (le_add_of_nonneg_right v.le) (by change q ≤ exp q;linarith [add_one_le_exp q])
  · rw [mul_comm (α/4)]
    apply (div_le_iff₀ (by positivity : 0 < α/4)).mp
    exact le_trans (le_add_of_nonneg_left u.le) (by change q ≤ exp q;linarith [add_one_le_exp q])

#print axioms guard_exists
end AiryODE

namespace AiryODE.Guard
variable {Ω : Type*} [MeasurableSpace Ω] {l b A M α V h : ℝ}
  (g : Guard Ω l b A M α V)

def budgetAt (x : ℝ) := g.q*exp (g.L*x)
def chargeLoss := g.C*exp (g.budgetAt V)
def gain (T : ℝ) := exp (g.q-2*T*g.chargeLoss-g.budgetAt V) * g.p

theorem gain_pos (T : ℝ) : 0 < g.gain T := mul_pos (exp_pos _) g.pp
theorem chargeLoss_pos : 0 < g.chargeLoss := mul_pos g.Cpos (exp_pos _)
theorem Bpos : 0 < g.B := zero_lt_one.trans_le g.large

theorem budget_mono : Monotone g.budgetAt :=
  fun _ _ hx => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx g.Lpos.le)) g.qp.le

structure Small (g : Guard Ω l b A M α V) (h : ℝ) : Prop where
  mesh : Mesh h b A
  low : 2*g.B^2*M*h ≤ α
  mid : 3*g.B*A*h^2 ≤ 1/2
  margin : α*h^2 ≤ 1
  loss : g.chargeLoss*h ≤ α/4

theorem eventually_small : ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Ioc (0:ℝ) δ, g.Small h := by
  obtain ⟨r,hr,u⟩ := eventually_mesh b A
  let w := fun x : ℝ => max (max (2*g.B^2*M*x-α) (3*g.B*A*x^2-1/2))
    (max (α*x^2-1) (g.chargeLoss*x-α/4))
  have c : Continuous w := by unfold w;fun_prop
  have e : w 0 < 0 := by
    simp only [w,max_lt_iff,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    have := g.low
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  obtain ⟨s,hs,q⟩ := Metric.eventually_nhds_iff.mp
    (c.continuousAt (x := 0) |>.eventually (gt_mem_nhds e))
  refine ⟨min r (s/2),by positivity,?_⟩
  intro x hx
  have a := le_min_iff.mp hx.2
  have f : w x < 0 := q (show dist x 0 < s by rw [Real.dist_eq,sub_zero,abs_of_pos hx.1];linarith [a.2])
  simp only [w,max_lt_iff] at f
  exact ⟨u x ⟨hx.1,a.1⟩,sub_nonpos.mp f.1.1.le,sub_nonpos.mp f.1.2.le,
    sub_nonpos.mp f.2.1.le,sub_nonpos.mp f.2.2.le⟩

#print axioms eventually_small
end AiryODE.Guard
