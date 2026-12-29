import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! Uniform comparison with the pole on any fixed right half-strip.
No quantitative prime number theorem is needed. -/
noncomputable section
open Real Filter Topology
namespace DeltaOrder

private def regular : ℂ → ℂ :=
  Function.update (fun s => (s-1) * riemannZeta s) 1 1

private theorem regular_continuous : Continuous regular := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases eq_or_ne s 1 with rfl|hs
  · exact continuousAt_update_same.mpr riemannZeta_residue_one
  · exact (continuousAt_update_of_ne hs).mpr
      ((continuousAt_id.sub continuousAt_const).mul (differentiableAt_riemannZeta hs).continuousAt)

private theorem regular_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : regular s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl|hne
  · simp [regular]
  rw [regular, Function.update_of_ne hne]
  exact mul_ne_zero (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_le_re hs)

/-- The displacement has positive real part a and imaginary part b. -/
def argZ (a b : ℝ) : ℂ := 1 + (⟨a,b⟩ : ℂ)

@[simp] lemma argZ_re (a b : ℝ) : (argZ a b).re = 1 + a := rfl
@[simp] lemma argZ_im (a b : ℝ) : (argZ a b).im = b := by simp [argZ]

private theorem arg_bounds {a : ℝ} (ha : 0 < a) (b : ℝ) :
    0 < ‖argZ a b - 1‖ ∧ ‖argZ a b - 1‖ ≤ a + |b| ∧
      a + |b| ≤ 2 * ‖argZ a b - 1‖ := by
  simp only [argZ,add_sub_cancel_left]
  have x := Complex.abs_re_le_norm (⟨a,b⟩ : ℂ)
  have y := Complex.abs_im_le_norm (⟨a,b⟩ : ℂ)
  have z := Complex.norm_le_abs_re_add_abs_im (⟨a,b⟩ : ℂ)
  simp only [abs_of_pos ha] at x y z
  exact ⟨ha.trans_le x,z,by linarith⟩

/-- Uniform including arbitrarily close approaches to the pole. -/
theorem zeta_uniform (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 0 < a → a + |b| ≤ R →
      |log ‖riemannZeta (argZ a b)‖ + log (a + |b|)| ≤ C := by
  let S := Metric.closedBall (1:ℂ) R ∩ {s : ℂ | 1 ≤ s.re}
  have comp : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have ct : ContinuousOn (fun s => log ‖regular s‖) S := by
    intro s hs
    exact ((regular_continuous.continuousAt.norm).log
      (norm_ne_zero_iff.mpr (regular_ne_zero hs.2))).continuousWithinAt
  obtain ⟨C,hC⟩ := comp.exists_bound_of_continuousOn ct
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨|C|+log 2,by positivity,?_⟩
  intro a b ha hab
  obtain ⟨hp,hlow,hhigh⟩ := arg_bounds ha b
  have hs : 1 < (argZ a b).re := by simp [ha]
  have hmem : argZ a b ∈ S :=
    ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlow.trans hab),hs.le⟩
  have hb := hC _ hmem
  have hne := sub_ne_zero.mp (norm_pos_iff.mp hp)
  rw [Real.norm_eq_abs, regular, Function.update_of_ne hne, norm_mul,
    log_mul hp.ne' (norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_le_re hs.le))] at hb
  have lo := log_le_log hp hlow
  have hi := log_le_log (hp.trans_le hlow) hhigh
  rw [log_mul (by norm_num) hp.ne'] at hi
  obtain ⟨b₁,b₂⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith [le_abs_self C],by linarith [le_abs_self C]⟩

#print axioms zeta_uniform
end DeltaOrder
