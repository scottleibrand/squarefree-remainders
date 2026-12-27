import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Protected
open Real Finset
noncomputable section

lemma exp_sum_bound {t : ℝ} (ht : 0 < t) (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    ∑ p ∈ s, exp (-(p-1:ℝ) * t) ≤ 1/t := by
  have h := (hasSum_geometric_of_lt_one (exp_pos (-t)).le (exp_lt_one_iff.mpr (by linarith))).mul_left (exp (-t))
  have inj : Set.InjOn (fun p => p-2) (↑s : Set ℕ) := by
    intro a ha b hb e
    have := hs a ha
    have := hs b hb
    dsimp at e
    omega
  calc
    _ = ∑ i ∈ s.image (fun p => p-2), exp (-t) * exp (-t)^i := by
      rw [sum_image inj]
      refine sum_congr rfl fun p hp => ?_
      rw [← exp_nat_mul, ← exp_add, Nat.cast_sub (hs p hp)]
      push_cast
      congr 1
      ring
    _ ≤ exp (-t) * (1-exp (-t))⁻¹ := by
      rw [←h.tsum_eq]
      exact h.summable.sum_le_tsum _ (by intros; positivity)
    _ = 1/(exp t - 1) := by
      rw [exp_neg]
      have : 0 < exp t - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
      have h1 := exp_pos t
      have h2 : 0 < 1-(exp t)⁻¹ := by rw [←exp_neg]; exact sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
      field_simp
    _ ≤ _ := one_div_le_one_div_of_le ht (by linarith [add_one_le_exp t])

def seriesCost := ∑' k : ℕ, (1:ℝ)/(k+1:ℝ)^2

lemma series_sum : HasSum (fun k : ℕ => (1:ℝ)/(k+1:ℝ)^2) seriesCost := by
  have h := (summable_nat_add_iff (f := fun k : ℕ => (1:ℝ)/(k:ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ)))
  simp only [Nat.cast_add_one] at h
  exact h.hasSum

/-- The total cost of the second endpoints grows at most as 1/t. -/
theorem exp_product {t : ℝ} (ht : 0 < t) (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    ∑ p ∈ s, -log (1-exp (-(p-1:ℝ)*t)) ≤ seriesCost/t := by
  have h (p : ℕ) (hp : p ∈ s) : |exp (-(p-1:ℝ)*t)| < 1 := by
    rw [abs_of_pos (exp_pos _),exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by have : (2:ℝ) ≤ p := by exact_mod_cast hs p hp
                                    linarith) ht
  apply hasSum_le _ (hasSum_sum (fun p hp => hasSum_pow_div_log_of_abs_lt_one (h p hp)))
    (series_sum.div_const t)
  intro k
  have pk : 0 < (k:ℝ) + 1 := by positivity
  simp_rw [div_eq_mul_inv, ←sum_mul]
  simp only [← div_eq_mul_inv]
  have a : ∑ p ∈ s, exp (-(p-1:ℝ)*t)^(k+1) ≤ 1/(t*(k+1:ℝ)) := by
    refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_)) (exp_sum_bound (mul_pos ht pk) s hs)
    rw [←exp_nat_mul,Nat.cast_add_one]
    congr 1
    ring
  exact (div_le_div_of_nonneg_right a pk.le).trans_eq (by field_simp)

#print axioms exp_product
end
end Protected
