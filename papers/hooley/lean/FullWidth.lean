import BandConstants
import DeltaNormalized

/-! Entry point for the passage from the fixed-band limits to all fixed
positive widths. The remaining input concerns bounded frequencies only. -/
open Filter Topology Finset DeltaOrder
noncomputable section
namespace DeltaLimit
open Width

theorem constant_lower {c : ℝ} (hp : Tendsto (P 1) atTop (𝓝 c)) :
    1/Real.pi^2 ≤ c := by
  have h0 := largeLog.inv_tendsto_atTop
  have h : Tendsto (fun x : ℕ => (1 + (Real.log x)⁻¹)^2 * P 1 x) atTop (𝓝 c) := by
    simpa using ((h0.const_add 1).pow 2).mul hp
  refine le_of_tendsto_of_tendsto total_limit h ?_
  filter_upwards [largeLog.eventually (eventually_gt_atTop 0)] with x hx
  have h1 := (Real.log_pos_iff (Nat.cast_nonneg x)).mp hx
  have b := finiteCover x (show (0:ℝ) ≤ 1 by norm_num)
  simp only [one_pow,one_mul,target] at b
  unfold P
  calc
    _ ≤ (Real.log x+1)^2 * (∑ n ∈ Icc 1 x, delta n 1 ^ 2) /
        ((x:ℝ)*(Real.log x)^3) := div_le_div_of_nonneg_right b (by positivity)
    _ = _ := by field_simp

theorem fromBands (hc : BandConvergence) :
    ∃ b : ℝ → ℝ, ∃ c : ℝ, 0 < c ∧
      (∀ R : ℝ, 0 < R → Tendsto (fun x : ℕ =>
        (∑ n ∈ Finset.Icc 1 x, weight (fun _ => 1) n * bandHeight R x n ^ 2) /
          total (fun _ => 1) x) atTop (𝓝 (b R))) ∧
      Tendsto b atTop (𝓝 (Real.pi^2 * c)) ∧
      ∀ w : ℝ, 0 < w → Tendsto (fun x : ℕ =>
        (∑ n ∈ Finset.Icc 1 x, delta n w ^ 2) / ((x:ℝ)*Real.log x)) atTop (𝓝 (w^2*c)) := by
  unfold BandConvergence at hc
  choose! b hb using hc
  have h (R : ℝ) (hR : 0 < R) :
      Tendsto (H R) atTop (𝓝 (b R * (1/Real.pi^2))) := by
    refine ((hb R hR).mul total_limit).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have ht := zero_lt_one.trans_le (total_ge_one hx)
    dsimp only [H,pool]
    rw [← mul_div_assoc,div_mul_cancel₀ _ ht.ne']
  obtain ⟨c,hb',hw⟩ := complete_bands (b := fun R => b R * (1/Real.pi^2)) rawPair h
  have hc1 : Tendsto (P 1) atTop (𝓝 c) := by simpa using hw 1 zero_lt_one
  have hp : 0 < c := lt_of_lt_of_le (by positivity) (constant_lower hc1)
  refine ⟨b,c,hp,hb,?_,hw⟩
  refine (hb'.const_mul (Real.pi^2)).congr' ?_
  filter_upwards with R
  field_simp [Real.pi_ne_zero]

#print axioms constant_lower
#print axioms fromBands
end DeltaLimit
