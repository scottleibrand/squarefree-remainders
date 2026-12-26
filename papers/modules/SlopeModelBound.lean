import SlopeModelMoment

/-! A tail bound for any event forcing many nonempty rows. The cost of all
small rows is bounded by the same factorial estimate as in the sieve. -/
namespace Slope
open Finset Filter Real TowellStatement
open scoped Classical
noncomputable section

variable {P S : Finset ℕ} {W p t : ℕ} {F : Score} {a c x : ℝ} {f : ℕ → ℕ}

lemma small_product (pr : ∀ p ∈ P, 0 < p) (W : ℕ) :
    (∏ p ∈ P, small_cost W p) ≤ exp W ^ 2 := by
  unfold small_cost
  rw [← prod_filter]
  apply le_trans _ (ShiftGap.initial_budget W)
  unfold ShiftGap.budget
  rw [sdiff_empty]
  have sub : (P.filter fun p => p ≤ W) ⊆ Ioc 0 W := by
    intro p hp
    obtain ⟨m,le⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨pr p m,le⟩
  apply prod_le_prod_of_subset_of_one_le₀ sub
  · intro p _
    unfold ShiftGap.cost
    positivity
  intro p hp _
  obtain ⟨pos,le⟩ := mem_Ioc.mp hp
  exact one_le_pow₀ ((one_le_div (by exact_mod_cast pos : 0 < (p:ℝ))).mpr (by exact_mod_cast le))

lemma clipped_product (pr : ∀ p ∈ P, 0 < p) (wp : 0 < W) :
    (∏ p ∈ P, exp ((W:ℝ)^2 * ShiftGap.clipped W p)) ≤ exp (2 * W) := by
  let M := ∑ p ∈ P, p
  have sub : P ⊆ Ioc 0 M := fun p hp =>
    mem_Ioc.mpr ⟨pr p hp,single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hp⟩
  rw [← exp_sum,← mul_sum,exp_le_exp]
  apply (mul_le_mul_of_nonneg_left (ShiftGap.clipped_sum W M wp sub) (sq_nonneg (W:ℝ))).trans
  exact le_of_eq (by field_simp)

theorem product_bound (pr : ∀ p ∈ P, 0 < p) (wp : 0 < W) (size : S.card ≤ W) :
    (∏ p ∈ P, rate (weight W S) p) ≤ exp (4 * W) := by
  apply le_trans (b:=∏ p ∈ P, small_cost W p * exp ((W:ℝ)^2 * ShiftGap.clipped W p))
  · exact prod_le_prod₀ (fun p _ => rate_nn W p S)
      (fun p m => (rate_upper (pr p m) size).trans (majorant wp (pr p m)))
  rw [prod_mul_distrib]
  apply (mul_le_mul (small_product pr W) (clipped_product pr wp)
    (prod_nonneg (fun _ _ => (exp_pos _).le)) (by positivity)).trans
  rw [sq,← exp_add,← exp_add]
  exact le_of_eq (by ring_nf)

theorem charge {D : ℝ} (pr : ∀ p ∈ P, 0 < p) (wp : 0 < W) (size : S.card ≤ W)
    (one : ∀ s, F s ≤ 1)
    (force : ∀ f, legal P f → 0 < F (record P S f) → D ≤ (active P S f).card) :
    model P S F ≤ exp (4 * W - D * log W) := by
  let k := exp (-(D * log W))
  have bound (f : ℕ → ℕ) (ok : legal P f) :
      F (record P S f) ≤ k * ∏ p ∈ P, weight W S p (f p) := by
    rw [weight_product]
    by_cases no : F (record P S f) ≤ 0
    · exact no.trans (by unfold k;positivity)
    apply (one _).trans
    have eq : (W:ℝ)^(active P S f).card = exp ((active P S f).card * log W) := by
      rw [exp_nat_mul,exp_log (by positivity)]
    unfold k
    rw [eq,← exp_add,one_le_exp_iff]
    rw [add_comm,← sub_eq_add_neg]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (force f ok (not_le.mp no))
      (log_natCast_nonneg _))
  apply (average _ _ bound).trans
  apply (mul_le_mul_of_nonneg_left (product_bound pr wp size) (exp_pos _).le).trans
  rw [← exp_add]
  exact le_of_eq (by ring_nf)

end
end Slope
