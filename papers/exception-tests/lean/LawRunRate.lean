import LawForecast

/-! The limiting density is a uniform main term for runs of length up to a positive multiple of log X. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open ShiftGap Early Filter
open scoped Topology
namespace Runs
variable {L M : ℕ} {ε γ : ℝ}

theorem forecast_limit {β : ℝ} (h : Estimate M β C) (lt : β < 1) (lp : 1 ≤ L) :
    Tendsto (forecast L) atTop (𝓝 (Early.α L)) := by
  have shrink := ((tendsto_rpow_neg_atTop (sub_pos.mpr lt)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  rw [mul_zero] at shrink
  have diff : Tendsto (fun X => Branch.freq X (actual L) - forecast L X) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ shrink
    filter_upwards [h,eventually_ge_atTop ((2^L)^M),eventually_gt_atTop 0] with X e cap xp
    have pos : (0:ℝ) < X := by positivity
    change |Branch.freq X (actual L) - forecast L X| ≤ C*(X:ℝ)^(-(1-β))
    rw [neg_sub,rpow_sub_one pos.ne',← mul_div_assoc,Branch.freq,← div_mul_cancel₀
      (forecast L X) pos.ne',div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos pos,
      mul_comm (forecast L X)]
    exact div_le_div_of_nonneg_right (e L lp cap X le_rfl) pos.le
  have w := (Early.density L).sub diff
  simp only [sub_sub_cancel,sub_zero] at w
  exact w

theorem uniform_runs (ep : 0 < ε) :
    ∃ M : ℕ, 2 ≤ M ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ L : ℕ, 1 ≤ L → (2^L)^M ≤ X →
        |(Branch.count X (actual L):ℝ) - X*Early.α L| ≤ C*(X:ℝ)^(423/709+ε) := by
  let δ := min ε (1/10)
  obtain ⟨M,mp,C,cp,h⟩ := estimate (show 0 < δ by unfold δ;positivity)
  have lt : 423/709+δ < 1 := by linarith [show δ ≤ 1/10 from min_le_right ..]
  refine ⟨M,mp,C,cp,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with X step xp
  intro L lp cap
  apply le_trans _ (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ X by exact_mod_cast xp)
    (show 423/709+δ ≤ 423/709+ε from by gcongr; exact min_le_left ..)) cp.le)
  apply le_of_tendsto ((tendsto_const_nhds (x:=(Branch.count X (actual L):ℝ))).sub
    ((tendsto_const_nhds (x:=(X:ℝ))).mul (forecast_limit h lt lp))).abs
  filter_upwards [eventually_ge_atTop X] with T t
  exact step L lp cap T t

end Runs

end
end PairBound.Law
