import AiryChain

/-! The exponential starting vector, a strictly positive initial projection
uniform on both grids, and elementary bounds for spatial intervals. -/
noncomputable section
open Set Real MeasureTheory
namespace AiryODE
variable {ρ : Measure ℝ} {l b h r : ℝ}

def seed (grid : Grid ρ) (hh : 0 < h) (hu : h ≤ 1) : Space ρ :=
  (env_mem grid one_pos hh hu).toLp (env h 1)

theorem seed_ae (grid : Grid ρ) (hh : 0 < h) (hu : h ≤ 1) :
    ⇑(seed grid hh hu) =ᵐ[ρ] env h 1 := (env_mem grid one_pos hh hu).coeFn_toLp

theorem seed_positive (grid : Grid ρ) (hh : 0 < h) (hu : h ≤ 1) :
    Nonneg (seed grid hh hu) := by
  filter_upwards [seed_ae grid hh hu] with x a
  rw [a]; exact env_pos h 1 x

theorem seed_bound (grid : Grid ρ) (hh : 0 < h) (hu : h ≤ 1) :
    ‖seed grid hh hu‖ ≤ price 1 := env_norm grid one_pos hh hu

variable [IsLocallyFiniteMeasure ρ]

theorem grid_span (grid : Grid ρ) (n k : ℕ) :
    ρ.real (Ico (n:ℝ) (↑n + (k:ℝ))) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have u : ρ.real (Ico ((n:ℝ)+k) (↑n+k+1)) = 1 := by
      simpa [times] using grid (n+k)
    rw [Nat.cast_succ,← add_assoc,
      ← Ico_union_Ico_eq_Ico (show (n:ℝ) ≤ n+k by simp) (by linarith),
      measureReal_union Ico_disjoint_Ico_same measurableSet_Ico measure_Ico_lt_top.ne
        measure_Ico_lt_top.ne, ih,u]

theorem grid_prefix (grid : Grid ρ) {t : ℝ} (ht : 0 ≤ t) :
    ρ.real (Ico (0:ℝ) t) ≤ t+1 := by
  have e := grid_span grid 0 ⌈t⌉₊
  simp only [Nat.cast_zero,zero_add] at e
  exact (measureReal_mono (Ico_subset_Ico le_rfl (Nat.le_ceil t)) measure_Ico_lt_top.ne).trans
    (e.trans_le (Nat.ceil_lt_add_one ht).le)

theorem start_floor (hl : 0 < l) (hb : l ≤ b) :
    ∃ p : ℝ, 0 < p ∧ ∀ {ρ : Measure ℝ} [IsLocallyFiniteMeasure ρ] (grid : Grid ρ)
      {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) (r : ℝ), r ∈ Icc l b →
        p ≤ projection h r (seed grid hh hu) := by
  obtain ⟨c,hc,cmin⟩ := compact_floor (b := b*4) hl
  obtain ⟨D,d⟩ := domination hl
  refine ⟨c*exp (-4),by positivity,?_⟩
  intro ρ inst grid h hh hu r hr
  let n := ⌈h⁻¹⌉₊
  let B := Ico (n:ℝ) (↑n + (n:ℝ))
  have a : 1 ≤ h*(n:ℝ) := by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hh).mp (Nat.le_ceil _)
  have bnd : h*(n:ℝ) ≤ 2 := by
    have p := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (inv_nonneg.mpr hh.le)).le hh.le
    rw [mul_add,mul_inv_cancel₀ hh.ne',mul_one] at p
    exact p.trans (by linarith)
  have low (x : ℝ) (hx : x ∈ B) : h*(c*exp (-4)) ≤ test h r x * env h 1 x := by
    have x0 := (Nat.cast_nonneg n).trans hx.1
    have e : h*x ≤ 4 := by linarith only [bnd,mul_le_mul_of_nonneg_left hx.2.le hh.le]
    have f : 1 ≤ h*x := a.trans (mul_le_mul_of_nonneg_left hx.1 hh.le)
    have q : r*(h*x) ∈ Icc l (b*4) :=
      ⟨(mul_one l).symm.trans_le (mul_le_mul hr.1 f one_pos.le (hl.le.trans hr.1)),
       mul_le_mul hr.2 e (zero_le_one.trans f) (hl.le.trans hb)⟩
    rw [test,env,cut_right x0,cut_right x0,shape,envelopeFn,one_mul,mul_mul_mul_comm,
      ← sq,Real.sq_sqrt hh.le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (cmin _ q) (exp_le_exp.mpr (neg_le_neg e))
      (exp_pos _).le (hc.le.trans (cmin _ q))) hh.le
  have int : Integrable (fun x => test h r x * env h 1 x) ρ :=
    (d.mem grid hl hh hu hr.1).integrable_mul (env_mem grid one_pos hh hu)
  have y := setIntegral_mono_on (integrableOn_const (measure_Ico_lt_top (μ := ρ)).ne)
    int.integrableOn measurableSet_Ico low
  rw [setIntegral_const,grid_span grid n n,smul_eq_mul] at y
  unfold projection pair
  rw [integral_congr_ae (show (fun x => test h r x * seed grid hh hu x) =ᵐ[ρ]
      fun x => test h r x * env h 1 x by
        filter_upwards [seed_ae grid hh hu] with x ex; rw [ex])]
  refine le_trans ?_ (y.trans (setIntegral_le_integral int (Filter.Eventually.of_forall
    (fun x => mul_nonneg (test_pos hh.le (hl.le.trans hr.1) x) (env_pos h 1 x)))))
  linarith only [mul_le_mul_of_nonneg_right a (mul_nonneg hc.le (exp_pos (-4)).le)]

#print axioms grid_span
#print axioms start_floor
end AiryODE
