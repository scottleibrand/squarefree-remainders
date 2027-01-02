import ShrinkAnnulus
noncomputable section
open Filter Topology Real CenterWindow DeltaLimit Finset
namespace Shrink

/-- Arithmetic target in physical log coordinates. No limiting density is needed. -/
def BandEstimate (γ : ℝ) : Prop :=
  ∃ (F : ℝ → ℕ → ℕ → ℝ) (g : ℕ → ℝ), Summable g ∧
    ∀ᶠ x in atTop, ∀ i : ℕ, (2:ℝ)^i < (log x)^(1+γ) →
      (∀ n ∈ Icc 1 ⌊x⌋₊, ∀ y, |ann x i n y| ≤ F x i n) ∧ size x (F x i) ≤ g i

def cutoff (γ x : ℝ) := ⌈log ((log x)^(1+γ)) / log 2⌉₊

theorem power {c γ : ℝ} (hc : HasConstant c) (pc : 0 < c) (band : BandEstimate γ)
    {w : ℝ → ℝ} (pw : ∀ᶠ x in atTop, 0 < w x) (tw : Tendsto w atTop (𝓝 0))
    (fine : Tendsto (fun x => w x * (log x)^γ) atTop atTop) :
    Tendsto (fun x => ratio x (w x)) atTop (𝓝 c) := by
  let m := cutoff γ
  have h2 := log_pos (show (1:ℝ)<2 by norm_num)
  have res : Tendsto (fun x => w x * freq x (m x)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ fine
    filter_upwards [pw,eventually_gt_atTop (1:ℝ)] with x p hx
    have hl := log_pos hx
    apply mul_le_mul_of_nonneg_left _ p.le
    apply (le_div_iff₀ hl).mpr
    rw [mul_comm]
    have h : log x * (log x)^γ = (log x)^(1+γ) := by rw [rpow_add hl,rpow_one]
    rw [h,← log_le_log_iff (by positivity) (by positivity),log_pow]
    exact (div_le_iff₀ h2).mp (Nat.le_ceil _)
  obtain ⟨F,g,hg,est⟩ := band
  have env : ∀ᶠ x in atTop, ∀ i < m x,
      (∀ n ∈ Icc 1 ⌊x⌋₊, ∀ y, |ann x i n y| ≤ F x i n) ∧ size x (F x i) ≤ g i := by
    filter_upwards [est,eventually_gt_atTop (1:ℝ)] with x e hx i hi
    have hl := log_pos hx
    apply e
    rw [← log_lt_log_iff (by positivity) (by positivity),log_pow]
    exact (lt_div_iff₀ h2).mp (Nat.lt_ceil.mp hi)
  let e (x : ℝ) (n : ℕ) := ∑ i ∈ range (m x), clip F costD x i n
  have sm : Tendsto (fun x => size x (e x)) atTop (𝓝 0) := by
    have hd (i : ℕ) : 0 ≤ costD i :=
      add_nonneg (add_nonneg (mul_nonneg (by norm_num) (slope_pos _))
        (mul_nonneg (by norm_num) (slope_pos _))) (slope_pos _)
    apply osc_cost m hd hg
    filter_upwards [env] with x h i hi
    exact ⟨fun n hn => (abs_nonneg _).trans ((h i hi).1 n hn 0),(h i hi).2⟩
  have cost : Tendsto (fun x => size x (fun n => first x n + e x n)) atTop (𝓝 0) := by
    have a := (drift _ (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (slope_pos 1)) (slope_pos 0))).add sm
    rw [add_zero] at a
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
      (Eventually.of_forall fun _ => by unfold size; positivity)
      (Eventually.of_forall fun x => triangle _ (first x) (e x))
  apply via_noise hc pc pw tw (fun x => blur x (m x))
    ((eventually_gt_atTop (1:ℝ)).mono fun _ hx => Tent.prob (freq_pos hx _))
    (fun _ hd => tails res hd) _ cost
  filter_upwards [env,eventually_gt_atTop (1:ℝ)] with x h hx n hn a b hab
  exact osc_flat hx _ _ hab (fun i hi => (h i hi).1 n hn)

theorem powers :
    ∃ c : ℝ, 3 / (Real.pi ^ 2 * (3/2 - Real.log 2)) ≤ c ∧ HasConstant c ∧
      ∀ γ : ℝ, BandEstimate γ → ∀ δ : ℝ, 0 < δ → δ < γ →
        Tendsto (fun x => ratio x ((log x)^(-δ))) atTop (𝓝 c) := by
  obtain ⟨c,lb,p,h⟩ := Hooley.second_moment
  refine ⟨c,lb,h,fun γ hg δ hd he => power h p hg ?_
    ((tendsto_rpow_neg_atTop hd).comp tendsto_log_atTop) ?_⟩
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact rpow_pos_of_pos (log_pos hx) _
  · refine ((tendsto_rpow_atTop (show 0 < -δ + γ by linarith)).comp
      tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact rpow_add (log_pos hx) _ _

#print axioms power
#print axioms powers
end Shrink
