import SquareLift
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.Dirichlet

open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section
namespace DivisorMean

lemma below {x : ℝ} (h : x < 1) (f : ArithmeticFunction ℝ) : summ f x = 0 := by
  have h0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr h
  simp [summ,h0]

lemma square_sum (f g : ArithmeticFunction ℝ) {x : ℝ} (hx : 0 ≤ x) :
    summ (liftSq f * g) x =
      ∑' k : ℕ, f k * summ g (x/(k:ℝ)^2) := by
  classical
  rw [summ_mul _ _ hx, tsum_eq_sum (s := Icc 1 ⌊x⌋₊.sqrt)]
  · let s := (Icc 1 ⌊x⌋₊).filter IsSquare
    have hsub : s ⊆ Icc 1 ⌊x⌋₊ := filter_subset _ _
    rw [← sum_subset hsub]
    · symm
      refine sum_bij (fun k _ => k^2) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨h1,h2⟩ := mem_Icc.mp hk
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨one_le_pow₀ h1,(Nat.le_sqrt').mp h2⟩,
          ⟨k, pow_two _⟩⟩
      · exact fun _ _ _ _ eq => Nat.pow_left_injective (by decide : 2 ≠ 0) eq
      · intro n hn
        obtain ⟨h1,k,rfl⟩ := mem_filter.mp hn
        rw [← pow_two] at *
        refine ⟨k,mem_Icc.mpr ⟨?_,Nat.le_sqrt'.mpr (mem_Icc.mp h1).2⟩,rfl⟩
        have h := (mem_Icc.mp h1).1
        exact Nat.one_le_iff_ne_zero.mpr fun e => by simp [e] at h
      · intro k _
        rw [lift_sq,Nat.cast_pow]
    · intro n hn h
      rw [lift_not (show ¬IsSquare n from fun he => h (mem_filter.mpr ⟨hn,he⟩)),zero_mul]
  · intro k hk
    by_cases h0 : k = 0
    · simp [h0]
    have hl : x < (k:ℝ)^2 := by
      by_contra! h
      exact hk (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h0, Nat.le_sqrt'.mpr
        ((Nat.le_floor_iff hx).mpr (by simpa using h))⟩)
    rw [below ((div_lt_one (by positivity)).mpr hl),mul_zero]

def component (x : ℝ) (k : ℕ) :=
  M k * summ four (x/(k:ℝ)^2) / (x*(Real.log x)^3)

lemma each (k : ℕ) : Tendsto (fun x => component x k) atTop
    (𝓝 ((M k/(k:ℝ)^2)*(1/6))) := by
  by_cases hk : k = 0
  · simp [component,hk,M]
  have hn : 0 < (k:ℝ)^2 := by positivity
  have ht : Tendsto (fun x : ℝ => x/(k:ℝ)^2) atTop atTop :=
    tendsto_id.atTop_div_const hn
  have hl : Tendsto (fun x : ℝ => Real.log (x/(k:ℝ)^2) / Real.log x) atTop (𝓝 1) := by
    have h := (Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul
      (Real.log ((k:ℝ)^2))).const_sub 1
    rw [mul_zero, sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hp := Real.log_pos hx
    rw [Real.log_div (by linarith) hn.ne',Pi.inv_apply]
    field_simp
  have h := ((four_limit.comp ht).const_mul (M k/(k:ℝ)^2)).mul (hl.pow 3)
  rw [one_pow,mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ), ht.eventually (eventually_gt_atTop (1:ℝ))]
    with x hx hy
  have l := Real.log_pos hx
  have l' := Real.log_pos hy
  have xp := zero_lt_one.trans hx
  unfold component
  simp only [Function.comp_apply]
  field_simp

lemma dominated {x : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ Real.log x) (k : ℕ) :
    ‖component x k‖ ≤ 15*(1/(k:ℝ)^2) := by
  by_cases hk : k = 0
  · simp [component,hk,M]
  let y := x/(k:ℝ)^2
  have hx0 := zero_lt_one.trans_le hx
  have hl0 := zero_lt_one.trans_le hl
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hy0 : 0 < y := by unfold y; positivity
  by_cases hy : 1 ≤ y
  case neg =>
    rw [component,below (lt_of_not_ge hy),mul_zero,zero_div,norm_zero]
    positivity
  have hxy : y ≤ x := div_le_self hx0.le (one_le_pow₀ hk1)
  have hly := Real.log_nonneg hy
  have hll := Real.log_le_log hy0 hxy
  have habs : |summ four y| ≤ 15*y*(Real.log x)^3 := by
    have h1 := four_error _ hy
    have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ 1+Real.log y)
      (by linarith : 1+Real.log y ≤ 2*Real.log x) 2
    have h3 := pow_le_pow_left₀ hly hll 3
    have h4 := pow_le_pow_right₀ hl (by decide : 2 ≤ 3)
    have hp := pow_nonneg hly 3
    rw [show 2+1=3 by decide] at h1
    refine abs_le.mpr ?_
    constructor <;> nlinarith only [abs_le.mp h1, mul_le_mul_of_nonneg_left h2 hy0.le,
      mul_le_mul_of_nonneg_left h3 hy0.le, mul_le_mul_of_nonneg_left h4 hy0.le,
      mul_nonneg hy0.le hp]
  have hm : |M k| ≤ 1 := by
    rw [M,intCoe_apply]
    exact_mod_cast (abs_moebius_le_one (n := k))
  rw [component,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by positivity : 0 < x*(Real.log x)^3)]
  apply (div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) hm).trans habs)
    (by positivity)).trans
  unfold y
  exact le_of_eq (by field_simp)

theorem T_limit_series :
    Tendsto (fun x : ℝ => summ T x / (x*(Real.log x)^3)) atTop
      (𝓝 ((∑' k : ℕ, M k/(k:ℝ)^2)*(1/6))) := by
  have hs := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left (15:ℝ)
  have t := tendsto_tsum_of_dominated_convergence hs each
    (by
      filter_upwards [eventually_ge_atTop (1:ℝ),
        Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with x hx hh
      exact dominated hx hh)
  rw [tsum_mul_right] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  unfold component
  rw [identity,U,square_sum M four hx,tsum_div_const]

end DivisorMean
