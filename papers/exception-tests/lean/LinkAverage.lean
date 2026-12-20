import LinkBase

namespace PairBound.Law.Link
open Finset Real WeightedGap Correlation Filter
open scoped Classical Topology
noncomputable section
open ShiftGap Early Runs Far
variable {P H : Finset ℕ} {p t z u c i j L X T n : ℕ} {D E : Record}

/-- Telescoping reserve to pay for deleting residue zero. -/
def K (z : ℕ) : ℝ := 1 + 1/(z:ℝ)

lemma pool_step {f g : ℕ → ℝ} (hp : 3 < p) (hz : p ≤ z) (pos : ∀ t, 0 ≤ g t)
    (nn : 0 ≤ f 0)
    (keep : ∀ t < p^2, t ≠ 0 → K (p-1)*g t ≤ 72*f t)
    (drop : ∀ t < p^2, t ≠ 0 → K (p-1)*g 0 ≤ 72*f t) :
    K z * (∑ t ∈ range (p^2), g t) ≤ 72 * ∑ t ∈ range (p^2), f t := by
  let S := range (p^2)
  have h : 0 ∈ S := mem_range.mpr (by positivity)
  have a : K (p-1)*((∑ t ∈ S, g t) - g 0) ≤ 72*∑ t ∈ S, f t := by
    rw [← sum_erase_eq_sub h,Finset.mul_sum,Finset.mul_sum]
    refine le_trans (sum_le_sum (fun t ht => keep t (mem_range.mp (mem_erase.mp ht).2)
      (mem_erase.mp ht).1)) ?_
    rw [sum_erase_eq_sub h]
    linarith
  have b : ((p:ℝ)^2-1)*(K (p-1)*g 0) ≤ 72*∑ t ∈ S, f t := by
    have eq : ((S.erase 0).card:ℝ) = (p:ℝ)^2-1 := by
      rw [card_erase_of_mem h,Nat.cast_sub (card_pos.mpr ⟨0,h⟩)]
      simp [S]
    rw [← eq,← nsmul_eq_mul,← sum_const,Finset.mul_sum]
    refine le_trans (sum_le_sum (fun t ht => drop t (mem_range.mp (mem_erase.mp ht).2)
      (mem_erase.mp ht).1)) ?_
    rw [sum_erase_eq_sub h]
    linarith
  have ep : K (p-1)*((p:ℝ)^2-1) = K p*(p:ℝ)^2 := by
    unfold K
    rw [Nat.cast_sub (show 1 ≤ p by omega),Nat.cast_one]
    have w : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
    have w' : 0 < (p:ℝ)-1 := by linarith
    field_simp
    ring
  have hz' : K z ≤ K p := by
    unfold K
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hz))
  apply le_trans (mul_le_mul_of_nonneg_right hz' (sum_nonneg (fun t _ => pos t)))
  have pf : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  have p2 : 0 < (p:ℝ)^2-1 := by nlinarith
  change K p * (∑ t ∈ S, g t) ≤ 72*∑ t ∈ S, f t
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (p:ℝ)^2)
  linarith only [mul_le_mul_of_nonneg_right a p2.le,b,
    congrArg (fun x : ℝ => x*(∑ t ∈ S, g t)) ep]

end
end PairBound.Law.Link
