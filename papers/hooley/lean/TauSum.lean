import TauIdentity
import Mathlib.Analysis.Normed.Group.Tannery

open Finset ArithmeticFunction Filter Topology
open scoped ArithmeticFunction.Moebius
noncomputable section
namespace DivisorMean

def block (x : ℝ) (d : ℕ) := (μ d : ℝ) * summ four (x/(d:ℝ)^2)

lemma summ_small (x : ℝ) (hx : x < 1) : summ four x = 0 := by
  simp [summ, Nat.floor_eq_zero.mpr hx]

lemma block_zero (x : ℝ) : block x 0 = 0 := by simp [block]

lemma block_small {x : ℝ} {d : ℕ} (h : x < (d:ℝ)^2) : block x d = 0 := by
  by_cases hd : d = 0
  · exact hd ▸ block_zero x
  have pos : 0 < (d:ℝ)^2 := by positivity
  rw [block,summ_small _ ((div_lt_one pos).mpr h),mul_zero]

theorem tau_sum (x : ℝ) (hx : 0 ≤ x) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)^2) = ∑' d, block x d := by
  simp_rw [tau_square_apply]
  change summ (sqMu * four) x = _
  rw [summ_mul sqMu four hx]
  have support (d : ℕ) (hd : block x d ≠ 0) : d^2 ∈ Icc 1 ⌊x⌋₊ := by
    have d0 : d ≠ 0 := fun h => hd (h.symm ▸ block_zero x)
    apply mem_Icc.mpr
    refine ⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ d0),(Nat.le_floor_iff hx).mpr ?_⟩
    rw [Nat.cast_pow]
    exact le_of_not_gt (fun h => hd (block_small h))
  have small (d : ℕ) (h : d^2 ∈ Icc 1 ⌊x⌋₊) : d ∈ Icc 1 ⌊x⌋₊ := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨by nlinarith,by nlinarith⟩
  have outside (d : ℕ) (h : d ∉ Icc 1 ⌊x⌋₊) : block x d = 0 :=
    by_contra fun h' => h (small d (support d h'))
  rw [tsum_eq_sum outside]
  symm
  refine sum_bij_ne_zero (fun d _ _ => d^2) (fun d _ h => support d h)
    (fun a _ _ b _ _ h => by nlinarith) ?_ ?_
  · intro n hn nz
    have e : n.sqrt ^ 2 = n := by
      by_contra no
      exact nz (by simp [sqMu,no])
    refine ⟨n.sqrt,small n.sqrt (e.symm ▸ hn),?_,e⟩
    intro h
    apply nz
    simpa only [block,sqMu,coe_mk,ite_true,← Nat.cast_pow,e] using h
  · intro d _ _
    rw [sqMu_sq,Nat.cast_pow,block]

def normalizedBlock (x : ℝ) (d : ℕ) := block x d / (x*(Real.log x)^3)

lemma normalized_limit (d : ℕ) :
    Tendsto (fun x => normalizedBlock x d) atTop (𝓝 ((μ d : ℝ)/(d:ℝ)^2 / 6)) := by
  by_cases hd : d = 0
  · simp [hd,normalizedBlock,block_zero]
  have dp : 0 < (d:ℝ)^2 := by positivity
  have high : Tendsto (fun x : ℝ => x/(d:ℝ)^2) atTop atTop :=
    tendsto_id.atTop_div_const dp
  have a := four_limit.comp high
  have b : Tendsto (fun x : ℝ => 1-Real.log ((d:ℝ)^2)/Real.log x) atTop (𝓝 1) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=Real.log ((d:ℝ)^2))).div_atTop Real.tendsto_log_atTop))
  have c := ((a.mul (b.pow 3)).const_mul ((μ d : ℝ)/(d:ℝ)^2))
  rw [one_pow,mul_one,← mul_div_assoc,mul_one] at c
  apply c.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ), high.eventually (eventually_gt_atTop (1:ℝ))]
    with x hx hy
  have x0 := zero_lt_one.trans hx
  have lx := Real.log_pos hx
  have ly := Real.log_pos hy
  dsimp only [Function.comp_apply,normalizedBlock,block]
  rw [show 1-Real.log ((d:ℝ)^2)/Real.log x =
       Real.log (x/(d:ℝ)^2)/Real.log x by
    rw [Real.log_div x0.ne' dp.ne']; field_simp]
  field_simp

lemma normalized_dom {x : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ Real.log x) (d : ℕ) :
    ‖normalizedBlock x d‖ ≤ 15 * (1/(d:ℝ)^2) := by
  by_cases hd : d = 0
  · simp [hd,normalizedBlock,block_zero]
  by_cases sm : x < (d:ℝ)^2
  · rw [normalizedBlock,block_small sm,zero_div,norm_zero]
    positivity
  have dp : 0 < (d:ℝ)^2 := by positivity
  have x0 := zero_lt_one.trans_le hx
  have lx := zero_lt_one.trans_le hl
  let y := x/(d:ℝ)^2
  have hy : 1 ≤ y := (one_le_div dp).mpr (le_of_not_gt sm)
  have hy0 := zero_lt_one.trans_le hy
  have le : y ≤ x := div_le_self x0.le (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hd)))
  have ly := Real.log_nonneg hy
  have lly := Real.log_le_log hy0 le
  have e := four_error y hy
  have limit : |summ four y| ≤ 15*y*(Real.log x)^3 := by
    calc
      _ ≤ |summ four y - 1/6*y*(Real.log y)^3| + |1/6*y*(Real.log y)^3| := by
        simpa only [sub_zero] using abs_sub_le (summ four y) (1/6*y*(Real.log y)^3) 0
      _ ≤ 7/2*y*(1+Real.log y)^2 + 1/6*y*(Real.log y)^3 :=
        add_le_add e (abs_le.mpr ⟨neg_le_self (by positivity),le_rfl⟩)
      _ ≤ 7/2*y*(2*Real.log x)^2 + 1/6*y*(Real.log x)^3 := by
        gcongr
        linarith
      _ ≤ _ := by
        have e1 : (Real.log x)^2 ≤ (Real.log x)^3 := by
          rw [pow_succ _ 2]; exact le_mul_of_one_le_right (sq_nonneg _) hl
        nlinarith [mul_le_mul_of_nonneg_left e1 hy0.le]
  have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
  rw [normalizedBlock,Real.norm_eq_abs,abs_div,abs_of_pos
    (by positivity : 0 < x*(Real.log x)^3),block,abs_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul hmu limit (abs_nonneg _) zero_le_one)
    (by positivity)).trans ?_
  dsimp only [y]
  field_simp
  linarith

#print axioms tau_sum
#print axioms normalized_limit
#print axioms normalized_dom

end DivisorMean
