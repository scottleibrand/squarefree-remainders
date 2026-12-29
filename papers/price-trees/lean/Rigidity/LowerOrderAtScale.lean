import Rigidity.LowerOrderPlan
import Rigidity.LowerOrderStep

/-! The only outstanding input at this interface is two-leaf submodularity.
A strict convex perturbation of the prescribed prefix values allows the
exchange proof to use a weak inequality at every fork. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical
noncomputable section

theorem lower_order_of_submod (hs : lowerSubmod)
    {z : ℝ} (hz : limitingExponent z) : lowerOrderAtScale z := by
  intro N B hb hn
  have hn' : 0 < N := by linarith
  let a := N / (2000*B)
  have ha : 1 ≤ a := by unfold a; rw [le_div_iff₀ (by positivity)]; linarith
  have ha' := zero_lt_one.trans_le ha
  let k := ⌊a^z⌋₊ + 1
  have hk : 2 ≤ k := by
    have hle : 1 ≤ ⌊a^z⌋₊ := Nat.le_floor (by simpa using one_le_rpow ha hz.1.le)
    omega
  have he := beta_regular hk
  obtain ⟨L,τ,σ,p,D,u,hc,hu,hu',hm⟩ := lowerTable_bounded hs hk
  obtain ⟨r,⟨F⟩⟩ := lowerSupport_exists hk hu hu'
  refine ⟨k,r,F.plan D hk hc hu hm,σ,hk,?_,?_,F.fixed D hk hc hu hm⟩
  · rw [← mul_rpow (by positivity) hn'.le,show 1/(2000*B)*N = a by unfold a; ring]
    simpa [k] using (Nat.lt_floor_add_one (a^z)).le
  have hf := (fixed_rate_of_restriction restrict_rule hz k hk).1
  have hl : (k:ℝ)-1 ≤ a^z := by
    simp only [k,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact Nat.floor_le (by positivity)
  have hk' : (0:ℝ)<(k:ℝ)-1 := by linarith [show (2:ℝ) ≤ k by exact_mod_cast hk]
  have hr := rpow_le_rpow_of_nonpos hk' hl (show -1/z ≤ 0 from div_nonpos_of_nonpos_of_nonneg
    (by norm_num) hz.1.le)
  rw [← rpow_mul ha'.le,mul_comm z,div_mul_cancel₀ _ hz.1.ne',rpow_neg_one] at hr
  have h₁ : N*a⁻¹ = 2000*B := by unfold a; field_simp
  change B ≤ N*(beta k/20)
  nlinarith [mul_le_mul_of_nonneg_left hr hn'.le,mul_le_mul_of_nonneg_left hf hn'.le]

end
end Rigidity
