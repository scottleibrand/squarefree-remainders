import FibreOverlap

/-! A uniform estimate for the tilted product, valid at any fixed exponent strictly larger than one. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

lemma product (low : 1/2 ≤ β) (hi : β < 1) (lt : 1 < (1+δ)*β) (s : Finset ℕ) (L : ℕ) :
    (∏ p ∈ s, (1 + fare δ L p)) ≤
      exp (2*Law.cost ((1+δ)*β)*(L:ℝ)^β) := by
  have su : Summable (Law.decay ((1+δ)*β)) :=
    Real.summable_one_div_nat_rpow.mpr lt
  have total := su.sum_le_tsum s (fun n _ => by unfold Law.decay;positivity)
  rw [mul_right_comm (2:ℝ)]
  apply le_trans _ (exp_le_exp.mpr (mul_le_mul_of_nonneg_left total
    (by positivity : 0 ≤ 2*(L:ℝ)^β)))
  rw [mul_sum,exp_sum]
  apply prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (fare_pos ..))
  intro p _
  apply (Law.damp (fare_pos δ L p) low hi.le).trans_eq
  unfold fare Law.decay
  rw [Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity)]
  congr 1
  ring

lemma costs (dp : 0 < δ) (ep : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ s : Finset ℕ, (∏ p ∈ s, (1 + fare δ L p)) ≤ size L ε := by
  obtain ⟨b,lo,hi⟩ := exists_between
    (show max (1/2:ℝ) (1/(1+δ)) < 1 from max_lt (by norm_num)
      ((div_lt_iff₀ (by positivity)).mpr (by linarith)))
  obtain ⟨low,up⟩ := max_lt_iff.mp lo
  have lt : 1 < (1+δ)*b := by rw [mul_comm];exact (div_lt_iff₀ (by positivity)).mp up
  let D := 2*Law.cost ((1+δ)*b)
  filter_upwards [Law.sublinear (D/ε) hi] with L big
  intro s
  refine (product low.le hi lt s L).trans ?_
  have h := rpow_le_rpow (exp_pos _).le big ep.le
  rw [← exp_mul,show D/ε*(L:ℝ)^b*ε = D*(L:ℝ)^b by field_simp] at h
  exact h

lemma intersection_cost (dp : 0 < δ) (ep : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ p : ℕ, 0 < p →
       1+1 ≤ (p:ℝ)^ε * (1 + fare δ L p) := by
  have v := (tendsto_rpow_atTop ep).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨k,hk⟩ := eventually_atTop.1 (v.eventually (eventually_ge_atTop 2))
  obtain ⟨N,u⟩ := exists_nat_gt ((k:ℝ)^(1+δ))
  filter_upwards [eventually_ge_atTop N] with L l
  intro p pp
  rcases le_total k p with h | h
  · have g : 2 ≤ (p:ℝ)^ε := hk p h
    exact le_trans (by linarith : (1:ℝ)+1 ≤ (p:ℝ)^ε)
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (fare_pos ..)))
  have d : (p:ℝ)^(1+δ) ≤ L := (rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr h) (by positivity)).trans (u.le.trans (Nat.cast_le.mpr l))
  have z : 1 ≤ fare δ L p := (one_le_div (by positivity : 0 < (p:ℝ)^(1+δ))).mpr d
  have a : 1 ≤ (p:ℝ)^ε := one_le_rpow (by exact_mod_cast pp) ep.le
  exact (add_le_add_right z _).trans (le_mul_of_one_le_left (by linarith) a)

end
end ShiftGap.Price.Fibre
