import SlopeModelAverage
import Reciprocal

/-! Nonempty rows. A row is active only if its draw hits a shift.
With at most W shifts, the expected weight of a single row is at
most 1 + (W/p)^2 when active rows receive weight W. -/
namespace Slope
open Finset Filter Real TowellStatement
open scoped Classical
noncomputable section

variable {P S : Finset ℕ} {W p t : ℕ} {F : Score} {a c x : ℝ} {f : ℕ → ℕ}

def residues (S : Finset ℕ) (p : ℕ) := S.image fun h => h % (p^2)
def active (P S : Finset ℕ) (f : ℕ → ℕ) := P.filter fun p => f p ∈ residues S p
def weight (W : ℕ) (S : Finset ℕ) (p t : ℕ) : ℝ := if t ∈ residues S p then W else 1

lemma weight_product (W : ℕ) (P S : Finset ℕ) (f : ℕ → ℕ) :
    (∏ p ∈ P, weight W S p (f p)) = (W:ℝ)^(active P S f).card := by
  unfold weight active
  rw [← prod_filter,prod_const]

lemma rate_upper (pp : 0 < p) (size : S.card ≤ W) :
    rate (weight W S) p ≤ 1 + ShiftGap.cost W p := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast pp
  apply (div_le_iff₀ (by positivity : 0 < (p:ℝ)^2)).mpr
  let A := (range (p^2)).filter fun t => t ∈ residues S p
  have count : A.card ≤ W :=
    (card_le_card (show A ⊆ residues S p from fun _ h => (mem_filter.mp h).2)).trans
      (card_image_le.trans size)
  calc
    _ ≤ ∑ t ∈ range (p^2), (1 + if t ∈ residues S p then (W:ℝ) else 0) := by
      apply sum_le_sum
      intro t _
      unfold weight
      split <;> simp
    _ = (p:ℝ)^2 + A.card * W := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_range,Nat.cast_pow,
        ← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ (p:ℝ)^2 + (W:ℝ)*W :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (by positivity))
    _ = _ := by unfold ShiftGap.cost;field_simp

lemma rate_nn (W p : ℕ) (S : Finset ℕ) : 0 ≤ rate (weight W S) p := by
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro t _
  unfold weight
  split <;> positivity

def small_cost (W p : ℕ) : ℝ := if p ≤ W then ShiftGap.cost W p else 1

lemma majorant (wp : 0 < W) (pp : 0 < p) :
    1 + ShiftGap.cost W p ≤ small_cost W p * exp ((W:ℝ)^2 * ShiftGap.clipped W p) := by
  have u : 0 < (p:ℝ) := by exact_mod_cast pp
  have v : 0 < (W:ℝ) := by exact_mod_cast wp
  unfold small_cost ShiftGap.clipped ShiftGap.wt ShiftGap.cost
  split
  · rename_i le
    rw [max_eq_left le,show (W:ℝ)^2 * (1 / (W:ℝ)^2) = 1 by field_simp]
    have cost : 1 ≤ ((W:ℝ)/p)^2 := one_le_pow₀ ((one_le_div u).mpr (by exact_mod_cast le))
    have e := mul_le_mul_of_nonneg_left (add_one_le_exp (1:ℝ))
      (sq_nonneg ((W:ℝ)/p))
    linarith
  rename_i gt
  rw [max_eq_right (by omega : W ≤ p),one_mul,mul_one_div,div_pow,add_comm]
  exact add_one_le_exp _

end
end Slope
