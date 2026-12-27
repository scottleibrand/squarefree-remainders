import DigitSmooth

namespace DigitCost
open Finset
noncomputable section

variable {I A : Type} [DecidableEq I] {M : ℝ} {k : ℕ}
  (L : ℕ → ℕ) (w : I → ℕ) (Q : Finset I) (T : Finset A) (slot : A → Finset I)

/-- Each prime power dividing q has its own slot with weight w(p).
A divisor u uses slot (p,v_p(u)+1) exactly where its exponent is deficient.
Different divisors use different subsets. Enlarging to all subsets is harmless. -/
theorem restriction_price (mp : 0 < M) (size : ∀ j : ℕ, 0 < j → 8*M ≤ (j:ℝ)*L j)
    (card : Q.card ≤ k) (cost : (∑ i ∈ Q, (w i:ℝ)) ≤ M)
    (valid : ∀ a ∈ T, slot a ⊆ Q) (inj : Set.InjOn slot T)
    (f : ℕ → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ price : A → ℝ, (∑ a ∈ T, price a) ≤ 2 ∧
      ∀ a ∈ T, ∀ x, |mixed ((slot a).toList.map w) (blur L k f) x| ≤ price a := by
  let u (i : I) := (w i:ℝ)/(4*M)
  have nn (i) : 0 ≤ u i := by unfold u; positivity
  have low : (∑ i ∈ Q, u i) ≤ 1/2 := by
    unfold u
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < 4*M)]
    linarith
  refine ⟨fun a => term u (slot a), ?_, ?_⟩
  · refine le_trans ?_ (all_differences (fun i _ => nn i) low)
    apply sum_le_sum_of_injOn slot inj
    · intro s hs
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
      exact mem_powerset.mpr (valid a ha)
    · exact fun _ _ => le_rfl
    · exact fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i _ => nn i)
  · intro a ha x
    have le : ((slot a).toList.map w).length ≤ k := by
      simpa using (card_le_card (valid a ha)).trans card
    refine (differences L mp size hf _ le x).trans_eq ?_
    simp only [fee, List.length_map, length_toList, List.map_map,prod_map_toList]
    rfl

#print axioms restriction_price
end
end DigitCost
