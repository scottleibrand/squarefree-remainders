import StefSharpUpper
import StefMarked
namespace StefPrime
open Real Finset Filter StefCount
open scoped Classical
noncomputable section

theorem ballot_verified : Ballot := by
  obtain ⟨C,hc,first⟩ := first_cost
  obtain ⟨D,hd,last⟩ := last_cost
  let d := exp (-2)/2
  let K := (C+D)/d
  have dp : 0 < d := by unfold d;positivity
  have kp : 0 < K := by unfold K;positivity
  refine ⟨K,d,kp,dp,?_⟩
  filter_upwards [first,last,eventually_ge_atTop 6] with n h₁ h₂ hn
  let F := pool n (endpt n)
  let ok := fun c => cost c n ≤ K ∧ lastCost c n ≤ K
  refine ⟨F.filter ok,⟨?_,?_,?_,?_⟩,?_⟩
  · intro c h a e
    exact distinct_slice n (endpt n) c (mem_filter.mp (mem_filter.mp h).1).1 a
      (mem_filter.mp (mem_filter.mp e).1).1
  · intro c h
    rw [pos,(mem_slice.mp (mem_filter.mp (mem_filter.mp h).1).1).1,mul_comm]
    exact (endpt_bounds hn).2.2.1
  · exact fun c h => (mem_filter.mp h).2.1
  · exact fun c h => (mem_filter.mp h).2.2
  · have retain : K * pathMass n F ≤ K * pathMass n (F.filter ok) +
        ((∑ c ∈ F, weight c n * cost c n) + (∑ c ∈ F, weight c n * lastCost c n)) := by
      unfold pathMass
      rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro c _
      have a : 0 ≤ cost c n := sum_nonneg fun _ _ => (exp_pos _).le
      have b : 0 ≤ lastCost c n := sum_nonneg fun _ _ => by positivity
      have v := wnn c n
      split
      · exact le_add_of_nonneg_right (by positivity)
      next h =>
        have m : K ≤ cost c n + lastCost c n := by
          by_contra! e
          exact h ⟨by linarith,by linarith⟩
        linarith only [mul_le_mul_of_nonneg_left m v]
    have t : 0 < pow3 n := by unfold pow3;positivity
    have l : 2*d ≤ pathMass n F * pow3 n := by
      rw [show 2*d=exp (-2) by unfold d;ring]
      exact (div_le_iff₀ t).mp (pool_lower hn)
    have k : K*d = C+D := div_mul_cancel₀ _ dp.ne'
    have r := mul_le_mul_of_nonneg_right retain t.le
    have w := mul_le_mul_of_nonneg_left l kp.le
    apply (div_le_iff₀ t).mpr
    apply le_of_mul_le_mul_left _ kp
    change K*d ≤ K*(pathMass n (F.filter ok) * pow3 n)
    change (∑ c ∈ F, weight c n * cost c n) * pow3 n ≤ C at h₁
    change (∑ c ∈ F, weight c n * lastCost c n) * pow3 n ≤ D at h₂
    linarith only [r,w,k,h₁,h₂]

theorem matching_order :
    (∀ A : ℝ, 1 < A → OrderReal (exceptions A) ∧ OrderReal (separated A)) ∧
    (∀ d : ℝ, 0 < d → OrderReal (quiet d)) :=
  fromBallot ballot_verified

#print axioms ballot_verified
#print axioms matching_order
end
end StefPrime
