import SetbackWheel

namespace ShiftGap.Orders.Wheel
open Finset Real Rankin
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
theorem longWheel {s : Finset ℕ}
    (h : ∀ q ∈ s, Allowed q ∧ 4096 < q ∧ 4*q ≤ (ord q)^2) :
    ∑ q ∈ s, base q ≤ 4/945 := by
  calc
    _ ≤ ∑ q ∈ s, (1/2)*Branch.w q := by
      apply sum_le_sum
      intro q hq
      obtain ⟨pr,_,le⟩ := h q hq
      have pos := pr.1.pos
      have lo : 2*√(q:ℝ) ≤ ord q := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,sq_sqrt (by positivity),show (2:ℝ)^2 = 4 by norm_num]
        exact_mod_cast le
      rw [base,Branch.w,one_div,one_div,one_div,← mul_inv,← mul_assoc,mul_comm 2,mul_assoc]
      have op := ord_pos pr
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left lo (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (tail (s:=s) (fun q hq =>
        ⟨(h q hq).1,(h q hq).2.1⟩)) (by norm_num : (0:ℝ) ≤ 1/2)).trans
      norm_num

theorem tailWheel {s : Finset ℕ} (h : ∀ q ∈ s, Allowed q ∧ 4096 < q) :
    ∑ q ∈ s, base q ≤ 1/192 + 4/945 := by
  rw [← sum_filter_add_sum_filter_not s (fun q => (ord q)^2 ≤ 4*q)]
  apply add_le_add
  · apply short_orders
    intro q hq
    obtain ⟨mem,sq⟩ := mem_filter.mp hq
    exact ⟨(h q mem).1,(h q mem).2,sq⟩
  apply longWheel
  intro q hq
  obtain ⟨mem,sq⟩ := mem_filter.mp hq
  exact ⟨(h q mem).1,(h q mem).2,(lt_of_not_ge sq).le⟩

theorem baseWheel {s : Finset ℕ} (h : ∀ q ∈ s, Allowed q) :
    ∑ q ∈ s, base q ≤ 8/25 + (1/192 + 4/945) := by
  rw [← sum_filter_add_sum_filter_not s (fun q => q ≤ 4096)]
  exact add_le_add
    (small_sum (fun q hq => ⟨h q (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩))
    (tailWheel (fun q hq => ⟨h q (mem_filter.mp hq).1,lt_of_not_ge (mem_filter.mp hq).2⟩))


theorem known : 364 ≤ ord 1093 ∧ 1755 ≤ ord 3511 := by
  have low (p l : ℕ) (hp : Allowed p)
      (h : ∀ i < l, 0 < i → i ∣ p-1 → ¬(2^i ≡ 1 [MOD p])) : l ≤ ord p := by
    by_contra! small
    exact h _ small (ord_pos hp) (ord_dvd hp) (ord_iff.mp (dvd_refl _))
  exact ⟨low _ _ (by unfold Allowed; decide +kernel) (by unfold Nat.ModEq; decide +kernel),
    low _ _ (by unfold Allowed; decide +kernel) (by unfold Nat.ModEq; decide +kernel)⟩

/-- Cost of any additional Wieferich primes in this particular finite set. -/
def outside (s : Finset ℕ) := ∑ q ∈ s \ {1093,3511}, extra q

theorem refined {s : Finset ℕ} (h : ∀ q ∈ s, Allowed q) :
    ∑ q ∈ s, density q ≤ 1/3 - 1/1800 + outside s := by
  have un : ∑ q ∈ s, extra q ≤ outside s + (1/364+1/1755) := by
    have a : extra 1093 ≤ 1/364 := by
      unfold extra
      split
      · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast known.1)
      norm_num
    have b : extra 3511 ≤ 1/1755 := by
      unfold extra
      split
      · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast known.2)
      norm_num
    have sub : s ⊆ (s \ {1093,3511}) ∪ ({1093,3511} : Finset ℕ) := by
      intro p hp
      by_cases h : p ∈ ({1093,3511} : Finset ℕ)
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
    apply (sum_le_sum_of_subset_of_nonneg (f:=extra) sub (fun q _ _ => by
      unfold extra; split <;> positivity)).trans
    rw [sum_union sdiff_disjoint,sum_pair (by decide : (1093:ℕ) ≠ 3511)]
    exact add_le_add le_rfl (add_le_add a b)
  apply (sum_le_sum (fun q hq => majorant (h _ hq))).trans
  rw [sum_add_distrib]
  linarith [baseWheel h]

#print axioms known
#print axioms refined
end
end ShiftGap.Orders.Wheel
