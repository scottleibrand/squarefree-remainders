import FibreCost

/-! Uniformly over every small product of primes, intersections cost at most an arbitrary positive power of the sample length. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

theorem budget (dp : 0 < δ) (ep : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ T ≤ 2^L, ∀ s ∈ menu T, mult δ s L T ≤ size L ε := by
  have h : 0 < ε/2 := by positivity
  filter_upwards [costs dp h,intersection_cost dp h] with L all share
  intro T small s hs
  have pt := (mem hs).2.2.le.trans small
  have le : (P s:ℝ)^(ε/2) ≤ size L (ε/2) :=
    rpow_le_rpow (by positivity) (by exact_mod_cast pt) h.le
  have eq : size L ε = size L (ε/2)*size L (ε/2) := by
    rw [← add,add_halves]
  rw [eq]
  have cp : 0 ≤ ∏ p ∈ primes T, (1 + fare δ L p) :=
    prod_nonneg fun _ _ => add_nonneg zero_le_one (fare_pos ..)
  apply le_trans _ (mul_le_mul le (all (primes T)) cp (size_pos ..).le)
  have pprod : (P s:ℝ)^(ε/2) =
      ∏ p ∈ primes T, if p ∈ s then (p:ℝ)^(ε/2) else 1 := by
    rw [prod_ite_mem,inter_eq_right.mpr (mem hs).2.1,
      Real.finsetProd_rpow _ (fun p : ℕ => (p:ℝ)) (by intros;positivity),P,Nat.cast_prod]
  rw [pprod,← prod_mul_distrib]
  apply prod_le_prod₀
  · intro p _
    split
    · exact add_nonneg zero_le_one (fare_pos ..)
    norm_num
  intro p hp
  by_cases inside : p ∈ s
  · simpa [inside] using share p ((mem hs).1.1 p inside).1.pos
  simp [inside]

theorem sum_sq (ep : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ T : ℕ, T^3 ≤ 2^L → ∀ A : Finset ℕ,
      (∀ n ∈ A, n ≤ 2^L) → ∀ c : ℕ,
      ∑ n ∈ A, (votes c L T n)^2 ≤ 72*2^L*mass c L T*size L ε := by
  have d : 0 < ε/2 := by positivity
  filter_upwards [budget d d] with L b
  intro T ht A h c
  have le := (Nat.le_self_pow (by decide : 3 ≠ 0) T).trans ht
  have v := second d ht h (b T le) c
  rw [Nat.cast_pow,Nat.cast_ofNat] at v
  rw [show size L ε = size L (ε/2)*size L (ε/2) by rw [← add,add_halves]]
  exact v.trans_eq (by unfold size;ring)

end
end ShiftGap.Price.Fibre
