import AiryDual

/-! Realize the abstract bounded-variation segments on actual orbits. -/
noncomputable section
open Set Real MeasureTheory
namespace AiryODE

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure ℝ} {μ : Measure Ω}
  {l b A M h Q : ℝ} [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop]
  [IsLocallyFiniteMeasure ρ]

-- The test at the right boundary of a new block belongs to the previous step.
-- Thus a change exactly at the interface is charged once.
def scale (j : ℕ → Step ρ μ l b A M) : ℕ → ℝ
  | 0 => (j 0).r
  | i+1 => (j i).r

def tv (j : ℕ → Step ρ μ l b A M) : ℕ → ℝ
  | 0 => 0
  | i+1 => tv j i + |(j i).r - scale j i|

omit [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] in
theorem tv_mono (j : ℕ → Step ρ μ l b A M) : Monotone (tv j) :=
  monotone_nat_of_le_succ (fun i => by rw [tv]; exact le_add_of_nonneg_right (abs_nonneg _))

omit [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] in
theorem scale_mem (j : ℕ → Step ρ μ l b A M) (i : ℕ) : scale j i ∈ Icc l b := by
  cases i with
  | zero => exact (j 0).dil
  | succ i => exact (j i).dil

def orbit (j : ℕ → Step ρ μ l b A M) (hh : 0 < h) (v : Space ρ) (i : ℕ) :=
  product j hh i v
def score (j : ℕ → Step ρ μ l b A M) (hh : 0 < h) (v : Space ρ) (i : ℕ) :=
  projection h (scale j i) (orbit j hh v i)

theorem restart (j : ℕ → Step ρ μ l b A M) (hh : 0 < h) (v : Space ρ) (k i : ℕ) :
    orbit j hh v (k+i) = product (fun n => j (k+n)) hh i (orbit j hh v k) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (j (k+i)).op hh (orbit j hh v (k+i)) =
      (j (k+i)).op hh (product (fun n => j (k+n)) hh i (orbit j hh v k))
    rw [ih]

theorem local_growth (j : ℕ → Step ρ μ l b A M)
    (mesh : Mesh h b A) (hc : 0 ≤ unitCost b A M)
    (small : exp (h * unitCost b A M / 2) ≤ 2)
    (v : Space ρ) (k i : ℕ) (hi : i * h^3 ≤ h) :
    ‖orbit j mesh.pos v (k+i)‖ ≤ 2 * ‖orbit j mesh.pos v k‖ := by
  rw [restart]
  exact ((product (fun n => j (k+n)) mesh.pos i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right
      ((uniform_upper _ mesh.pos mesh.unit i hi hc).trans small) (norm_nonneg _))

namespace Data
variable (d : Data Ω l b A M)

def budget := 2*d.D*price l
def rate (Q : ℝ) := 4*d.C*price l*exp Q

theorem price_pos (hl : 0 < l) : 0 < price l := by unfold price; positivity

theorem budget_pos : 0 < d.budget := by
  unfold budget; have := d.dom.pos; have := price_pos d.hl; positivity

theorem rate_pos (Q : ℝ) : 0 < d.rate Q := by
  unfold rate; have := d.Cpos; have := price_pos d.hl; positivity

include d in
theorem unit_pos : 0 < unitCost b A M :=
  unitCost_pos (d.hl.trans_le d.hlb) d.ha d.hm

theorem pay (Q : ℝ) {U W : ℝ} (hU : 0 ≤ U) (hw : W ≤ 2*U)
    (hh : 0 < h) :
    d.C*h^3*(price l*W) ≤ exp d.budget*U * exp (-Q) * (d.rate Q*h^3/2) := by
  have e : 1 ≤ exp d.budget := one_le_exp_iff.mpr d.budget_pos.le
  have a := mul_le_mul_of_nonneg_right e hU
  have b := mul_le_mul_of_nonneg_left (show W ≤ 2*(exp d.budget*U) by linarith)
    (show 0 ≤ d.C*h^3*price l by have := d.Cpos; have := price_pos d.hl; positivity)
  have r : exp (-Q) * exp Q = 1 := by rw [← exp_add, neg_add_cancel,exp_zero]
  unfold rate
  linarith only [b,congrArg (fun x => 2*d.C*h^3*price l*exp d.budget*U*x) r]

#print axioms restart
#print axioms local_growth
#print axioms pay

def blockVar (j : ℕ → Step ρ μ l b A M) (k i : ℕ) :=
  d.L * (tv j (k+i) - tv j k)
def blockTime (h Q : ℝ) (i : ℕ) := (i:ℝ)*(d.rate Q*h^3)

theorem time_step (h Q : ℝ) (i : ℕ) :
    d.blockTime h Q (i+1) - d.blockTime h Q i = d.rate Q*h^3 := by
  unfold blockTime; rw [Nat.cast_succ]; ring

omit [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] in
theorem var_step (j : ℕ → Step ρ μ l b A M) (k i : ℕ) :
    d.blockVar j k (i+1) - d.blockVar j k i =
      d.L * |(j (k+i)).r - scale j (k+i)| := by
  unfold blockVar
  rw [← Nat.add_assoc,tv]
  ring

def segment (grid : Grid ρ) (mesh : Mesh h b A) (j : ℕ → Step ρ μ l b A M)
    (v : Space ρ) (hv : Nonneg v)
    (small : exp (h*unitCost b A M / 2) ≤ 2)
    (step : d.rate Q*h^3 ≤ 1) (k m : ℕ) (hm : m*h^3 ≤ h) :
    NoGap.Segment ρ m (fun i => score j mesh.pos v (k+i)) (d.blockVar j k)
      (d.blockTime h Q) (exp d.budget * ‖orbit j mesh.pos v k‖) Q := by
  let U := orbit j mesh.pos v
  have up (i : ℕ) : Nonneg (U i) := product_pos j mesh.pos i hv
  have growth (i : ℕ) (hi : i < m) : ‖U (k+i)‖ ≤ 2*‖U k‖ :=
    local_growth j mesh d.unit_pos.le small v k i
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) (pow_nonneg mesh.pos.le 3)).trans hm)
  refine {
    f := fun i x => test h (scale j (k+i)) x * U (k+i) x
    g := fun i x => test h (j (k+i)).r x * U (k+i) x
    Y := fun _ => weightFn h l
    old := fun i _ => (d.dom.mem grid d.hl mesh.pos mesh.unit (scale_mem j (k+i)).1).integrable_mul
      (Lp.memLp (U (k+i)))
    newTest := fun i _ => (d.dom.mem grid d.hl mesh.pos mesh.unit (j (k+i)).dil.1).integrable_mul
      (Lp.memLp (U (k+i)))
    weighted := fun i _ => integrable_weighted d.dom grid d.hl mesh.pos mesh.unit
      (scale_mem j (k+i)).1 (U (k+i))
    positive := ?_
    mass := fun _ _ => rfl
    moment := ?_
    ratio := ?_
    adjoint := ?_
    v0 := by simp [blockVar]
    t0 := by simp [blockTime]
    vm := ?_
    tm := ?_
    cost := fun i _ => (d.time_step h Q i).trans_le step }
  · intro i _
    filter_upwards [up (k+i)] with x hx
    exact mul_nonneg (test_pos mesh.pos.le (d.hl.le.trans (scale_mem j _).1) x) hx
  · intro i hi
    have a := d.dom.moment grid d.hl mesh.pos mesh.unit (scale_mem j (k+i)).1
      (U (k+i)) (up _)
    have e : 2*d.D*price l ≤ exp d.budget := by
      apply le_trans _ (add_one_le_exp d.budget)
      unfold budget; linarith
    have z := mul_le_mul_of_nonneg_right e (norm_nonneg (U k))
    have b := mul_le_mul_of_nonneg_left (growth i hi)
      (mul_nonneg d.dom.pos.le (price_pos d.hl).le)
    exact a.trans (by change d.D*price l*‖U (k+i)‖ ≤ exp d.budget * ‖U k‖; linarith only [b,z])
  · intro i _
    rw [d.var_step]
    filter_upwards [up (k+i)] with x hx
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (d.ratio h mesh.pos _ (scale_mem j (k+i)) _ (j (k+i)).dil x) hx
  · intro i hi
    rw [d.time_step]
    exact (sub_le_sub_left (d.pay Q (norm_nonneg _) (growth i hi) mesh.pos) _).trans
      (d.adjoint grid (j (k+i)) mesh (U (k+i)) (up _))
  · intro i i' hle
    exact mul_le_mul_of_nonneg_left (sub_le_sub
      (tv_mono j (Nat.add_le_add_left hle k)) le_rfl) d.Lpos.le
  · intro i j hle
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle)
      (mul_nonneg (d.rate_pos Q).le (pow_nonneg mesh.pos.le 3))

#print axioms segment
end Data
end AiryODE
