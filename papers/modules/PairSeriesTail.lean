import PairSeriesProduct

/-! A uniform relative truncation bound lets one use the finite model
without a rate of convergence from the comparison theorem. -/
namespace PairSeries
open PairBound PairBound.Correlation PairBound.Law Finset Filter
open scoped Classical Topology
noncomputable section

private theorem cost (m : ℕ) (P : Finset ℕ) (pr : Primes P) :
    1 - product m P ≤ 2 * ∑ p ∈ P, ShiftGap.wt p := by
  induction P using Finset.induction_on with
  | empty => simp [product]
  | @insert p P hp ih =>
    have pr' : Primes P := fun q hq => pr q (mem_insert_of_mem hq)
    have lo : 0 ≤ 1 - product m P := by
      apply sub_nonneg.mpr
      simpa [product] using anti m pr' (empty_subset _)
    have local_cost : 1 - factor m p ≤ 2 * ShiftGap.wt p := by
      unfold factor ShiftGap.wt
      have n : 0 ≤ 1/(p:ℝ)^2 := by positivity
      split
      · linarith
      · exact le_of_eq (by ring)
    rw [sum_insert hp,show product m (insert p P) = factor m p * product m P
      by rw [product,prod_insert hp]; rfl]
    have saving := mul_nonneg (sub_nonneg.mpr (factor_bounds m (pr p (mem_insert_self _ _))).2) lo
    linarith [ih pr']

theorem tail_relative (m : ℕ) {T : ℕ} (tp : 0 < T) :
    product m (primes T) - series m ≤ (2 / T) * product m (primes T) := by
  rw [series_eq]
  apply le_of_tendsto ((tendsto_const_nhds (x:=product m (primes T))).sub (converges m))
  filter_upwards [eventually_ge_atTop T] with L tl
  have sub : primes T ⊆ primes L := fun p hp =>
    covers tl p (primes_ok T p hp) (mem_Icc.mp (mem_filter.mp hp).1).2
  let Q := primes L \ primes T
  have pr : Primes Q := fun p hp => primes_ok L p (mem_sdiff.mp hp).1
  have cut : Q ⊆ Ioc T L := by
    intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    exact mem_Ioc.mpr ⟨lt_of_not_ge fun h => b (covers le_rfl p (pr p hp) h),
      (mem_Icc.mp (mem_filter.mp a).1).2⟩
  have bound : ∑ p ∈ Q, ShiftGap.wt p ≤ 1/(T:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg cut (fun _ _ _ => by unfold ShiftGap.wt; positivity)).trans
      (ShiftGap.tail T L tp)
  have lim : 1 - product m Q ≤ 2/(T:ℝ) := by
    exact (cost m Q pr).trans ((mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  have lo : 0 ≤ product m (primes T) := by linarith [product_lower T m]
  have eq : product m Q * product m (primes T) = product m (primes L) := prod_sdiff sub
  change product m (primes T) - product m (primes L) ≤ _
  rw [← eq,← one_sub_mul]
  exact mul_le_mul_of_nonneg_right lim lo

theorem tail (m : ℕ) {T : ℕ} (tp : 0 < T) :
    0 ≤ product m (primes T) - series m ∧ product m (primes T) - series m ≤ 2/(T:ℝ) := by
  constructor
  · rw [series_eq]
    exact sub_nonneg.mpr (below m (primes_ok T))
  apply (tail_relative m tp).trans
  apply mul_le_of_le_one_right (by positivity)
  simpa [product] using anti m (primes_ok T) (empty_subset _)

#print axioms tail_relative
#print axioms tail
end
end PairSeries
