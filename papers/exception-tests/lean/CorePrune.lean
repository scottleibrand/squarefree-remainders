import CorePrice

namespace ShiftGap.Price.Shortlist
open Finset Real Filter Branch Early
open scoped Classical Topology
noncomputable section
variable {s t v : Finset ℕ} {n L q y : ℕ} {δ : ℝ}

lemma rate (dp : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, 0 < log L ∧ 3 ≤ δ * log L := by
  filter_upwards [log_grows.eventually (eventually_ge_atTop (3/δ)),
    eventually_gt_atTop 1] with L e lp
  exact ⟨log_pos (by exact_mod_cast lp),by rw [mul_comm];exact (div_le_iff₀ dp).mp e⟩

lemma drop_mass (dp : 0 < δ) (lp : 0 < log L) (big : 3 ≤ δ*log L)
    (hs : Envelope.Good s) (out : ∀ p ∈ s, ¬keep L p) :
    L * (∑ p ∈ s, Rankin.density p) * log L ≤ δ*L + δ*bill s := by
  have h : 64 ≤ height L := Nat.le_add_right ..
  have y : (log L)^2 ≤ (height L:ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (Nat.le_add_left ..))
  let a := s.filter Orders.W
  let b := s.filter (fun q => ¬Orders.W q)
  have ord := Orders.ordinary_tail (s:=b) h (fun q hq =>
    ⟨hs q (mem_filter.mp hq).1,
     lt_of_not_ge (fun v => out q (mem_filter.mp hq).1 (.inl v)),(mem_filter.mp hq).2⟩)
  have ordinary : L * (∑ p ∈ b, Rankin.density p) * log L ≤ δ*L := by
    have r : (∑ p ∈ b, Rankin.density p) * log L ≤ δ := by
      apply (mul_le_mul_of_nonneg_right ord lp.le).trans
      have hp : 0 < (height L:ℝ) := by
        have : 0 < height L := by omega
        positivity
      rw [div_mul_eq_mul_div,div_le_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_right big lp.le,mul_le_mul_of_nonneg_left y dp.le]
    rw [mul_assoc,mul_comm δ]
    exact mul_le_mul_of_nonneg_left r (by positivity)
  have special : L * (∑ p ∈ a, Rankin.density p) * log L ≤ δ*bill a := by
    unfold bill
    rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
    apply sum_le_sum
    intro q hq
    obtain ⟨m,w⟩ := mem_filter.mp hq
    have gt : L*(log L)^2 < log q * period q := lt_of_not_ge (fun le => out q m (.inr ⟨w,le⟩))
    have pp : (0:ℝ) < period q := by exact_mod_cast (finOrder (hs _ m)).orderOf_pos
    rw [Rankin.density,mul_one_div,div_mul_eq_mul_div,div_le_iff₀ pp]
    apply le_of_mul_le_mul_right _ lp
    have z := mul_le_mul_of_nonneg_right (show 1 ≤ δ*log L by linarith) (mul_nonneg
      (log_natCast_nonneg q) pp.le)
    linarith
  rw [← sum_filter_add_sum_filter_not s Orders.W,mul_add,add_mul,add_comm]
  exact add_le_add ordinary (special.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun q _ _ => log_natCast_nonneg q)) dp.le))

theorem prune (dp : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∃ s : Finset ℕ, ∃ n : ℕ, Envelope.Good s ∧ (∀ p ∈ s, keep L p) ∧
      quote L n s ≤ (1+2*δ)*value L + 2*δ*L := by
  filter_upwards [scale dp, rate dp] with L cost lr
  obtain ⟨s,⟨hs,n,cov⟩,e⟩ := spec L
  let t := s.filter (keep L)
  have sub : t ⊆ s := filter_subset ..
  have rem : Envelope.Good (s \ t) := fun p hp => hs p (mem_sdiff.mp hp).1
  have out : ∀ p ∈ s \ t, ¬keep L p := fun _ hp h =>
    (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
  refine ⟨t,n,fun _ h => hs _ (sub h),fun _ h => (mem_filter.mp h).2,?_⟩
  have d := drop_mass dp lr.1 lr.2 rem out
  have x := mul_le_mul_of_nonneg_right (missed cov hs t) lr.1.le
  unfold quote value
  rw [← e,bills hs,add_bill sub]
  linarith only [cost _ rem,d,x,mul_nonneg dp.le (bill_pos t)]

end
end ShiftGap.Price.Shortlist
