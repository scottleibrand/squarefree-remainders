import Rigidity.StationaryInputs

/-! Equality in the log inequality against a possibly deficient
probability vector forces agreement on both branches, even if one
of the alleged transition probabilities is zero. -/
namespace Ties.Link
open Real Finset
noncomputable section

def deficit (p r : Bool → ℝ) := ∑ i, p i*(log (p i)-log (r i))

lemma one_coordinate {p r : ℝ} (u : 0 ≤ p) (v : 0 < r) :
    p-r ≤ p*(log p-log r) ∧ (p-r = p*(log p-log r) → p=r) := by
  rcases u.eq_or_lt with e|e
  · subst p; constructor
    · linarith
    intro a; linarith
  have h := log_le_sub_one_of_pos (div_pos v e)
  rw [log_div v.ne' e.ne'] at h
  have b := mul_le_mul_of_nonneg_left h e.le
  rw [mul_sub p (r/p),mul_div_cancel₀ _ e.ne'] at b
  refine ⟨by linarith,fun eq => ?_⟩
  by_contra ne
  have z := log_lt_sub_one_of_pos (div_pos v e) (fun m => ne ((div_eq_one_iff_eq e.ne').mp m).symm)
  rw [log_div v.ne' e.ne'] at z
  have k := mul_lt_mul_of_pos_left z e
  rw [mul_sub p (r/p),mul_div_cancel₀ _ e.ne'] at k
  linarith

theorem exact_probabilities (p r : Bool → ℝ) (a : ∀ i, 0 ≤ p i) (b : ∑ i, p i = 1)
    (c : ∀ i, 0 < r i) (d : ∑ i, r i ≤ 1) :
    0 ≤ deficit p r ∧ (deficit p r = 0 → ∀ i, p i = r i) := by
  have f (i) (_ : i ∈ (univ : Finset Bool)) := (one_coordinate (a i) (c i)).1
  have m : 0 ≤ ∑ i, (p i-r i) := by rw [sum_sub_distrib,b]; linarith
  refine ⟨m.trans (sum_le_sum f),fun e i => (one_coordinate (a i) (c i)).2 ?_⟩
  exact (sum_eq_sum_iff_of_le f).mp (le_antisymm (sum_le_sum f) (e.le.trans m)) i (mem_univ _)

#print axioms Ties.Link.exact_probabilities
end
end Ties.Link
