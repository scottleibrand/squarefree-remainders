import BranchTrim

/-! A quantitative, unconditional asymptotic, with an explicit modulus of
convergence. The limit need not be specified in advance or assumed zero. -/
namespace ShiftGap.Branch
open Finset Real Filter
open scoped Topology Classical
noncomputable section

def cutoff (u : ℕ) := WeightedGap.gap u * limit u
def start (u : ℕ) := (cutoff u * limit u)^2 * 2^(WeightedGap.gap u)
def error (u : ℕ) := 4/√(limit u:ℝ)

variable {u X Y : ℕ} {v : Prop} {F G : Test}

theorem limit_big (hu : 3 ≤ u) : 1 < limit u ∧ u^2 ≤ limit u := by
  have h : 2 ≤ u^2 := by nlinarith
  have le : u^2 ≤ limit u := Nat.pow_le_pow_right (by omega) h
  exact ⟨lt_of_lt_of_le h le,le⟩

theorem cut_pos (hu : 3 ≤ u) : 0 < cutoff u := by
  have h : 0 < u := by omega
  unfold cutoff WeightedGap.gap limit
  positivity

theorem start_spec (hu : 3 ≤ u) (hx : start u ≤ X) :
    (cutoff u * limit u)^2 ≤ X ∧ tailCost (WeightedGap.gap u) (cutoff u) X ≤ 2/√(limit u:ℝ) := by
  have hp := cut_pos hu
  have ht := (limit_big hu).1
  have tp : 0 < limit u := by omega
  have tu : 0 < u := by omega
  have Lp : 0 < WeightedGap.gap u := by unfold WeightedGap.gap;positivity
  have ub : limit u ≤ (cutoff u * limit u)^2 :=
    (Nat.le_mul_of_pos_left (limit u) hp).trans (Nat.le_self_pow (by decide) _)
  have h : 2^WeightedGap.gap u * limit u ≤ X := by
    apply le_trans _ hx
    rw [start,mul_comm]
    exact Nat.mul_le_mul_right _ ub
  refine ⟨(Nat.le_mul_of_pos_right _ (by positivity)).trans hx,?_⟩
  have hT : 1 ≤ (limit u:ℝ) := by exact_mod_cast ht.le
  have hX : 0 < X := lt_of_lt_of_le (by positivity) h
  have h1 : (2:ℝ)^WeightedGap.gap u / X ≤ 1 / (limit u:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul];exact_mod_cast h
  have h2 : (WeightedGap.gap u:ℝ) / cutoff u = 1 / (limit u:ℝ) := by
    rw [cutoff,Nat.cast_mul]
    field_simp
  have sr : √(limit u:ℝ) ≤ (limit u:ℝ) := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  unfold tailCost
  rw [h2]
  apply le_trans _ (show 2/(limit u:ℝ) ≤ 2/√(limit u:ℝ) by gcongr)
  exact (add_le_add h1 le_rfl).trans_eq (by ring)

theorem uniform_compare (hu : 3 ≤ u) (hF : Family F v) (hG : Family G v)
    (hx : start u ≤ X) (hy : start u ≤ Y) :
    |rate F X - rate G Y| ≤ error u := by
  obtain ⟨sx,dx⟩ := start_spec hu hx
  obtain ⟨sy,dy⟩ := start_spec hu hy
  apply le_trans (compare_rates (cut_pos hu) (limit_big hu).1 (rule hu _) hF hG sx sy)
  have le := max_le dx dy
  unfold error
  exact (add_le_add le_rfl le).trans_eq (by ring)

theorem error_small (hu : 3 ≤ u) : error u ≤ 4/(u:ℝ) := by
  have ht : 0 < u := by omega
  have le : (u:ℝ) ≤ √(limit u:ℝ) := (le_sqrt (by positivity) (by positivity)).mpr
    (by exact_mod_cast (limit_big hu).2)
  unfold error
  gcongr

theorem small_error {ε : ℝ} (he : 0 < ε) : ∃ u : ℕ, 3 ≤ u ∧ error u < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4/ε)
  let u := n+3
  have hu : 3 ≤ u := by unfold u;omega
  have tu : 0 < (u:ℝ) := by unfold u;positivity
  refine ⟨u,hu,lt_of_le_of_lt (error_small hu) ?_⟩
  rw [div_lt_iff₀ tu,mul_comm]
  apply (div_lt_iff₀ he).mp
  exact hn.trans_le (Nat.cast_le.mpr (by unfold u;omega))

theorem cauchy (hF : Family F v) : CauchySeq (rate F) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨u,hu,small⟩ := small_error he
  refine ⟨start u,fun _ hx _ hy => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (uniform_compare hu hF hF hx hy) small

theorem bound_limit {d : ℝ} (tend : Tendsto (rate G) atTop (𝓝 d))
    (hF : Family F v) (hG : Family G v)
    (hu : 3 ≤ u) (hx : start u ≤ X) :
    |rate F X - d| ≤ error u := by
  apply le_of_tendsto ((tendsto_const_nhds (x:=rate F X)).sub tend).abs
  filter_upwards [eventually_ge_atTop (start u)] with Y hy
  exact uniform_compare hu hF hG hx hy

/-- The same absolute density for every odd-exception convention between
the finite-cover obstruction and failure with positive exponents only. -/
theorem common_density :
    ∃ d : ℝ, ∀ F, Family F True →
      Tendsto (rate F) atTop (𝓝 d) ∧
      ∀ u : ℕ, 3 ≤ u → ∀ X, start u ≤ X → |rate F X - d| ≤ error u := by
  obtain ⟨d,tend⟩ := cauchySeq_tendsto_of_complete (cauchy family_obstruction)
  refine ⟨d,?_⟩
  intro F h
  have bound : ∀ u : ℕ, 3 ≤ u → ∀ X, start u ≤ X → |rate F X - d| ≤ error u :=
    fun _ hu _ hx => bound_limit tend h family_obstruction hu hx
  refine ⟨Metric.tendsto_atTop.mpr ?_,bound⟩
  intro ε he
  obtain ⟨u,hu,small⟩ := small_error he
  refine ⟨start u,fun X hx => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (bound u hu X hx) small

theorem explicit_residual (hu : 3 ≤ u) (hx : start u ≤ X) :
    rate Residual X ≤ error u := by
  have h := uniform_compare hu family_residual family_empty hx hx
  have empty : rate (fun _ => False) X = 0 := by simp [rate,oddsOnly,freq,count]
  rw [empty,sub_zero] at h
  exact (le_abs_self _).trans h

end
end ShiftGap.Branch
