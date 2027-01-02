import ShrinkNoise
noncomputable section
open Filter Topology DeltaLimit CenterWindow Real Finset
namespace Shrink

theorem drift (D : ℝ) (hd : 0 ≤ D) :
    Tendsto (fun x => size x (fun n => D/(log x)^2 * tau n)) atTop (𝓝 0) := by
  have a := DivisorMean.tau_square_real.sqrt
  have h := (tendsto_log_atTop.const_div_atTop D).mul a
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hl := log_pos hx
  have hx0 := zero_lt_one.trans hx
  rw [scale_size x (by positivity : 0 ≤ D/(log x)^2)]
  change D/log x * √((∑ n ∈ Icc 1 ⌊x⌋₊, tau n ^ 2) / (x*log x^3)) = _
  rw [sqrt_div (by positivity),show x * log x ^ 3 = (log x)^2 * (x * log x) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq hl.le]
  unfold size
  field_simp

def clip (F : ℝ → ℕ → ℕ → ℝ) (D : ℕ → ℝ) (x : ℝ) (i n : ℕ) :=
  min (2*F x i n) (D i / (log x)^2 * tau n)

theorem osc_cost {F : ℝ → ℕ → ℕ → ℝ} {D g : ℕ → ℝ} (m : ℝ → ℕ)
    (hd : ∀ i, 0 ≤ D i) (hs : Summable g)
    (bounds : ∀ᶠ x in atTop, ∀ i < m x,
      (∀ n ∈ Icc 1 ⌊x⌋₊, 0 ≤ F x i n) ∧ size x (F x i) ≤ g i) :
    Tendsto (fun x => size x (fun n => ∑ i ∈ range (m x), clip F D x i n)) atTop (𝓝 0) := by
  let b (x : ℝ) (i : ℕ) := if i < m x then size x (clip F D x i) else 0
  have pos (x i) : 0 ≤ b x i := by unfold b size; split <;> positivity
  have tiny (i : ℕ) : Tendsto (fun x => b x i) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (drift _ (hd i))
      (Eventually.of_forall fun x => pos x i) ?_
    filter_upwards [bounds] with x hx
    unfold b
    split
    next hi =>
      apply size_le
      intro n hn
      have a := (hx i hi).1 n hn
      have d := hd i
      have t : 0 ≤ tau n := Nat.cast_nonneg _
      exact ⟨le_min (by positivity) (by positivity),min_le_right _ _⟩
    next => unfold size; positivity
  have bd : ∀ᶠ x in atTop, ∀ i, ‖b x i‖ ≤ 2*|g i| := by
    filter_upwards [bounds] with x hx i
    rw [Real.norm_of_nonneg (pos x i)]
    unfold b
    split
    next hi =>
      have a := hx i hi
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.2.trans (le_abs_self _))
        (by norm_num : (0:ℝ) ≤ 2))
      rw [← scale_size x (by norm_num : (0:ℝ) ≤ 2)]
      apply size_le
      intro n hn
      have y := a.1 n hn
      have d := hd i
      have t : 0 ≤ tau n := Nat.cast_nonneg _
      exact ⟨le_min (by positivity) (by positivity),min_le_left _ _⟩
    next => positivity
  have ts := tendsto_tsum_of_dominated_convergence (f:=b) (g:=fun _ => 0)
    (hs.abs.mul_left (2:ℝ)) tiny bd
  rw [tsum_zero] at ts
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ts
    (Eventually.of_forall fun _ => by unfold size; positivity) ?_
  filter_upwards with x
  have lim : HasSum (b x) (∑ i ∈ range (m x), b x i) :=
    hasSum_sum_of_ne_finset_zero (by intro i hi; simp [b,mt mem_range.mpr hi])
  rw [lim.tsum_eq]
  exact (join _ _ _).trans_eq (sum_congr rfl fun i hi => (ite_eq_left (mem_range.mp hi)).symm)

#print axioms drift
#print axioms osc_cost
end Shrink
