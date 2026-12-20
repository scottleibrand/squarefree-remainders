import LinkCount

namespace PairBound.Law.Link
open Finset Real WeightedGap Correlation Filter
open scoped Classical Topology
noncomputable section
open ShiftGap Early Runs Far
variable {P H : Finset ℕ} {p t z u c i j L X T n : ℕ} {D E : Record}

open Price
variable {β : ℝ}

theorem shifted (h : 28/43 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ c : ℕ, c.Coprime 36 →
      (2:ℝ)^L * Early.α (L+6) ≤ 36*(((hits c L).card:ℝ) + C * Price.size L β) := by
  obtain ⟨γ,gp,ok⟩ := Far.uniform (sub_pos.mpr h)
  rw [add_sub_cancel] at ok
  obtain ⟨C,cp,hc⟩ := ok 3 (by norm_num)
  obtain ⟨X,hX⟩ := eventually_atTop.mp hc
  refine ⟨C*(2:ℝ)^β,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop X,eventually_ge_atTop 3] with L lx lp
  intro c unit
  have u : (2:ℕ)^(L+1) = 2^L+2^L := by rw [pow_succ',two_mul]
  have v : L < (2:ℕ)^L := Nat.lt_two_pow_self
  apply le_of_tendsto ((Far.limit (by omega : 1 ≤ L+6)).const_mul ((2:ℝ)^L))
  filter_upwards [eventually_ge_atTop (2^(L+1))] with T xt
  have a := hX (2^(L+1)) (by omega) (primes T) (pad c L) (2^L+1) (2^L) (pay c L)
    (primes_ok T) (fun i hi => by rw [pow_one];exact (cap lp i hi).trans (by omega))
    (small gp lp (by omega)) (fun i hi => Nat.lt_succ_of_le (cap lp i hi))
    (by omega) (by omega) (by intro s; unfold pay; split <;> norm_num)
  have b := count_le unit xt
  have d := mul_le_mul_of_nonneg_left (comparison unit (show 3 ≤ T by omega) L)
    (show 0 ≤ (2:ℝ)^L by positivity)
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at a
  change |_ - _| ≤ C*Price.size (L+1) β at a
  rw [size_succ] at a
  unfold A at b d
  change (2:ℝ)^L * forecast (L+6) T ≤ _
  linarith only [b,d,(abs_le.mp a).1]

lemma step_six (L : ℕ) (β : ℝ) : Price.size (L+6) β = ((2:ℝ)^6)^β * Price.size L β := by
  unfold Price.size
  rw [add_comm L,pow_add,Real.mul_rpow (by positivity) (by positivity)]

/-- A comparison even at a single scale. All constants uniform over reduced classes. -/
theorem blocks (h : 28/43 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ c : ℕ, c.Coprime 36 →
      (exceptions (L+6) (2^(L+7)):ℝ) ≤ 2304*((hits c L).card:ℝ) + C*Price.size L β := by
  obtain ⟨K,kp,k⟩ := shifted h
  obtain ⟨D,dp,a⟩ := Price.transfer h
  obtain ⟨J,hJ⟩ := eventually_atTop.mp a
  refine ⟨2304*K+D*((2:ℝ)^6)^β,by positivity,?_⟩
  filter_upwards [k,eventually_ge_atTop J] with L step lp
  intro c unit
  have b := (abs_le.mp (hJ (L+6) (by omega))).2
  rw [step_six] at b
  unfold mean at b
  have down := mul_le_mul_of_nonneg_left (decrement (L+6)) (show (0:ℝ) ≤ 2^L by positivity)
  rw [pow_add (2:ℝ) L 6] at b
  change (exceptions (L+6) (2^(L+6+1)):ℝ) ≤ _
  norm_num at b ⊢
  linarith only [down,b,step c unit]

end
end PairBound.Law.Link
