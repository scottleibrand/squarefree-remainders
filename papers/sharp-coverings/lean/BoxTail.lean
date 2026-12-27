import BoxPeak
import Mathlib.Analysis.Normed.Group.Tannery

namespace Protected
open Real Finset Filter
open scoped Topology
noncomputable section

def quota (b K X : ℝ) (q : ℕ) :=
  exp (-2 * scale K q * X) * stage b (scale K q) q

lemma quotaNN (b K X : ℝ) (q : ℕ) : 0 ≤ quota b K X q :=
  mul_nonneg (exp_pos _).le (stageNN ..)

lemma quota_le {K X : ℝ} (hk : 0 < K) (hX : 0 ≤ X) (b : ℝ) (q : ℕ) :
    quota b K X q ≤ stage b (scale K q) q :=
  mul_le_of_le_one_left (stageNN ..) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (scale_ok hk q).1.le) hX))

theorem quota_zero {b K : ℝ} (hb : Budget b) (hk : scaleOK b K) :
    Tendsto (fun X => ∑' q, quota b K X q) atTop (𝓝 0) := by
  have h : ∀ q, Tendsto (fun X => quota b K X q) atTop (𝓝 0) := by
    intro q
    have e : (-2:ℝ)*scale K q < 0 :=
      mul_neg_of_neg_of_pos (by norm_num) (scale_ok hk.1 q).1
    have h := tendsto_exp_atBot.comp
      ((tendsto_id : Tendsto (fun X : ℝ => X) atTop atTop) |>.const_mul_atTop_of_neg e)
    simpa [Function.comp_def,quota] using h.mul_const (stage b (scale K q) q)
  have point : ∀ᶠ X : ℝ in atTop, ∀ q, ‖quota b K X q‖ ≤ stage b (scale K q) q := by
    filter_upwards [eventually_ge_atTop 0] with X hx q
    rw [Real.norm_of_nonneg (quotaNN ..)]
    exact quota_le hk.1 hx b q
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (f := quota b K) (g := fun _ => 0) (stage_sum hb hk) h point

/-- One threshold works simultaneously for all finite sets of primes,
regardless of the bans, their placement or the number of classes. -/
theorem small_quota {b : ℝ} (hb : Budget b) :
    ∃ K X : ℝ, 0 < K ∧ 0 < X ∧ ∀ P : Finset ℕ, ∑ q ∈ P, quota b K X q < 1 := by
  obtain ⟨K,hk⟩ := haveScale hb
  obtain ⟨X,hX,hi⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((quota_zero hb hk).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).exists
  refine ⟨K,X,hk.1,hX,fun P => ?_⟩
  have sum := Summable.of_nonneg_of_le (quotaNN b K X) (quota_le hk.1 hX.le b) (stage_sum hb hk)
  exact (sum.sum_le_tsum P (fun _ _ => quotaNN ..)).trans_lt hi

#print axioms small_quota
end
end Protected
