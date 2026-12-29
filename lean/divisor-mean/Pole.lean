import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Real.Pi.Bounds

/-! Uniform logarithmic zeta bounds on bounded frequency bands. -/
open Filter Topology
noncomputable section
namespace DivisorMean

def zpoint (L t : ℝ) : ℂ := 1 + ⟨1/L,2*Real.pi*t/L⟩

lemma zpoint_re {L : ℝ} (h : 0 < L) (t : ℝ) : 1 < (zpoint L t).re := by
  simp [zpoint,h]

theorem reg_bound (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 < s.re → ‖s-1‖ ≤ R →
      |Real.log ‖riemannZeta s‖ + Real.log ‖s-1‖| ≤ C := by
  let f := Function.update (fun s : ℂ => (s-1)*riemannZeta s) 1 1
  let K := Metric.closedBall (1:ℂ) R ∩ {s : ℂ | 1 ≤ s.re}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have hc : ContinuousOn (fun s => Real.log ‖f s‖) K := by
    intro s hs
    have hc : ContinuousAt f s := by
      rcases eq_or_ne s 1 with rfl|h
      · exact continuousAt_update_same.mpr riemannZeta_residue_one
      apply (continuousAt_update_of_ne h).mpr
      exact (continuousAt_id.sub continuousAt_const).mul (differentiableAt_riemannZeta h).continuousAt
    refine (hc.norm.log (norm_ne_zero_iff.mpr ?_)).continuousWithinAt
    rcases eq_or_ne s 1 with rfl|h
    · simp [f]
    rw [show f s = (s-1)*riemannZeta s from Function.update_of_ne h _ _]
    exact mul_ne_zero (sub_ne_zero.mpr h) (riemannZeta_ne_zero_of_one_le_re hs.2)
  obtain ⟨c,hc'⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨|c|,abs_nonneg _,fun s hs hR => ?_⟩
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  have h := hc' s ⟨by rwa [Metric.mem_closedBall,dist_eq_norm],hs.le⟩
  rw [Real.norm_eq_abs, show f s = (s-1)*riemannZeta s from Function.update_of_ne hn _ _,
    norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))
    (norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_le_re hs.le)),add_comm] at h
  exact h.trans (le_abs_self _)

lemma zpoint_size {L : ℝ} (h : 0 < L) (t : ℝ) :
    1 + |t| ≤ 10*(‖zpoint L t - 1‖*L) ∧
    ‖zpoint L t - 1‖ * L ≤ 10*(1 + |t|) := by
  have a := Complex.abs_re_le_norm (zpoint L t - 1)
  have b := Complex.abs_im_le_norm (zpoint L t - 1)
  have c := Complex.norm_le_abs_re_add_abs_im (zpoint L t - 1)
  rw [show (zpoint L t - 1).re = 1/L by simp [zpoint],abs_of_pos (by positivity)] at a c
  rw [show (zpoint L t - 1).im = 2*Real.pi*t/L by simp [zpoint],
    abs_div,abs_of_pos h,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at b c
  rw [← add_div] at c
  constructor
  · nlinarith [(div_le_iff₀ h).mp a, (div_le_iff₀ h).mp b, Real.pi_gt_three, abs_nonneg t]
  · nlinarith [(le_div_iff₀ h).mp c, Real.pi_lt_four, abs_nonneg t]

theorem pole {B : ℝ} (_hB : 0 < B) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ L t : ℝ, 1 ≤ L → |t| ≤ B*L →
      |Real.log ‖riemannZeta (zpoint L t)‖ - (Real.log L - Real.log (1+|t|))| ≤ A := by
  obtain ⟨c,hc,h⟩ := reg_bound (10*(1+B))
  refine ⟨c+Real.log 10,add_nonneg hc (Real.log_nonneg (by norm_num)),fun L t hL ht => ?_⟩
  have hp := zero_lt_one.trans_le hL
  have hs := zpoint_re hp t
  have hn : 0 < ‖zpoint L t - 1‖ := by
    rw [norm_pos_iff,sub_ne_zero]
    intro he
    rw [he] at hs
    simp at hs
  have ⟨lo,hi⟩ := zpoint_size hp t
  have h1 := Real.log_le_log (show 0 < 1 + |t| by positivity) lo
  have h2 := Real.log_le_log (show 0 < ‖zpoint L t - 1‖ * L by positivity) hi
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul hn.ne' hp.ne'] at h1
  rw [Real.log_mul hn.ne' hp.ne',Real.log_mul (by norm_num) (by positivity)] at h2
  have hi' : ‖zpoint L t - 1‖ ≤ 10*(1+B) := by
    apply (mul_le_mul_iff_left₀ hp).mp
    linarith
  have hh := abs_le.mp (h _ hs hi')
  rw [abs_le]
  constructor <;> linarith

end DivisorMean
